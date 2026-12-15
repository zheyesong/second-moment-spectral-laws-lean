#!/usr/bin/env python3
"""Build the project and audit explicitly named source declarations with Lean."""

from pathlib import Path
from datetime import datetime, timezone
import json
import hashlib
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
VERIFICATION.mkdir(exist_ok=True)


def project_source_hashes():
    paths = [ROOT / "EllipticLaw.lean", *sorted((ROOT / "EllipticLaw").rglob("*.lean"))]
    paths += [ROOT / name for name in [
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/check.py",
        "verification/MainStatements.lean", "verification/Section3Core.lean",
        "verification/section4-status.json", "verification/Section4Core.lean",
        "verification/section4-statement-review.json", "README.md",
        "verification/Section5Core.lean", "verification/section5-status.json",
        "verification/section5-statement-review.json",
        "verification/AbstractBridgeCore.lean", "verification/abstract-bridge-status.json",
        "verification/ArxivCore.lean", "docs/ARXIV_2611_25547.md",
    ]]
    return {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in paths}


initial_source_hashes = project_source_hashes()


def remove_comments(source: str) -> str:
    # These sources contain no strings with comment delimiters or nested comments.
    source = re.sub(r"/-.*?-/", "", source, flags=re.S)
    return re.sub(r"--[^\n]*", "", source)


declarations = []
theorems = []
for source_file in [ROOT / "EllipticLaw.lean", *sorted((ROOT / "EllipticLaw").rglob("*.lean"))]:
    source = remove_comments(source_file.read_text())
    prohibited = re.search(
        r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b"
        r"|\bdebug\.skipKernel(?:TC|TypeChecker)\b", source)
    if prohibited:
        sys.exit(f"Prohibited proof bypass in {source_file}: {prohibited.group(0)}")
    namespace_match = re.search(r"^namespace\s+([\w.]+)", source, re.M)
    if namespace_match is None:
        continue
    namespace = namespace_match.group(1)
    for kind, name in re.findall(
        r"\b(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([A-Za-z_][A-Za-z_0-9.]*)", source
    ):
        qualified = f"{namespace}.{name}"
        declarations.append(qualified)
        if kind in {"theorem", "lemma"}:
            theorems.append(qualified)



section5_status = json.loads((VERIFICATION / "section5-status.json").read_text())
section5_files = list((ROOT / "EllipticLaw/Section5").glob("*.lean"))
assert len(section5_files) == section5_status["section5_modules"]
assert sum(name.startswith("EllipticLaw.Section5.") for name in theorems) == section5_status["section5_proved_theorems"]
assert sum(len(path.read_text().splitlines()) for path in section5_files) == section5_status["section5_source_lines"]
assert not section5_status["full_section_5_proved"] or not section5_status["remaining"]
for result in section5_status["proved"]:
    for entry in result["entry_points"]:
        assert "EllipticLaw.Section5." + entry in declarations, entry

abstract_status = json.loads((VERIFICATION / "abstract-bridge-status.json").read_text())
abstract_files = list((ROOT / "EllipticLaw/Abstract").glob("*.lean"))
assert len(abstract_files) == abstract_status["modules"]
assert sum(name.startswith("EllipticLaw.Abstract.") for name in theorems) == abstract_status["proved_theorems"]
assert sum(len(path.read_text().splitlines()) for path in abstract_files) == abstract_status["source_lines"]
for result in abstract_status["proved"]:
    for entry in result["entry_points"]:
        assert "EllipticLaw.Abstract." + entry in declarations, entry


def run(command, logfile):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (VERIFICATION / logfile).write_text(result.stdout)
    if result.returncode:
        print(result.stdout)
        sys.exit(result.returncode)
    return result.stdout


build_output = run(["lake", "build"], "build.log")
run(["lake", "env", "lean", "verification/MainStatements.lean"], "statements.log")
run(["lake", "env", "lean", "verification/Section3Core.lean"], "section3-core.log")
run(["lake", "env", "lean", "verification/Section4Core.lean"], "section4-core.log")
run(["lake", "env", "lean", "verification/Section5Core.lean"], "section5-core.log")
run(["lake", "env", "lean", "verification/AbstractBridgeCore.lean"], "abstract-bridge-core.log")
run(["lake", "env", "lean", "verification/ArxivCore.lean"], "arxiv-core.log")
audit_file = VERIFICATION / "Audit.lean"
audit_file.write_text(
    "module\n\nimport EllipticLaw\n\n"
    + "\n".join(f"#print axioms {name}" for name in declarations)
    + "\n"
)
audit_output = run(["lake", "env", "lean", str(audit_file.relative_to(ROOT))], "axioms.log")

axioms = set()
for axiom_list in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", audit_output):
    axioms.update(item.strip() for item in axiom_list.split(",") if item.strip())
allowed = {"propext", "Classical.choice", "Quot.sound"}
unexpected = axioms - allowed
if unexpected or "sorryAx" in audit_output:
    sys.exit(f"Unexpected axiom dependencies: {sorted(unexpected)}")
if len(re.findall(r"(?:depends on axioms:|does not depend on any axioms)", audit_output)) != len(declarations):
    sys.exit("The axiom audit did not report every declaration.")
if project_source_hashes() != initial_source_hashes:
    sys.exit("Project sources changed during verification; rerun on the final sources.")
(VERIFICATION / "source-sha256.json").write_text(json.dumps(initial_source_hashes, indent=2) + "\n")

manifest = json.loads((ROOT / "lake-manifest.json").read_text())
summary = {
    "public_paper": "https://arxiv.org/abs/2611.25547v1",
    "public_paper_theorem_map": "docs/ARXIV_2611_25547.md",
    "section_numbering": "Historical section labels below refer to the earlier 54-page manuscript.",
    "arxiv_theorem11_explicit_consequences": True,
    "arxiv_theorem11_analytic_assumptions": "iid centered unit-variance Dini law; arbitrary diffuse doubly stochastic profiles; power small-ball hypothesis for the almost-sure conclusion",
    "checked_at_utc": datetime.now(timezone.utc).isoformat(),
    "build": "passed",
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_revision": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
    "audited_declarations": len(declarations),
    "proved_theorems": len(theorems),
    "project_modules": len(list((ROOT / "EllipticLaw").rglob("*.lean"))),
    "source_hash_manifest": "verification/source-sha256.json",
    "sources_unchanged_during_verification": True,
    "axioms": sorted(axioms),
    "sorryAx": False,
    "custom_axioms": False,
    "full_section_3_proved": True,
    "main_theorem": "EllipticLaw.almostSureEllipticLaw_proved",
    "paper_statement_coverage_complete": False,
    "coverage_scope": "Sections 3 and required Appendix A complete; Sections 4 and 5 requested results and examples complete in the concrete full-Fock/Wick model, with proved ordinary-freeness equivalence and representation-independent trace-log/Brown-law transfer",
    "requested_scope_statement_coverage_complete": True,
    "every_displayed_intermediate_bound_formalized": False,
    "alternative_intermediate_proofs": True,
    "remaining_statement_coverage": json.loads((VERIFICATION / "section5-status.json").read_text())["remaining"],
    "section3_named_results_proved": True,
    "mean_bounded_lipschitz_convergence_proved": True,
    "appendix_A2_heterogeneous_laws_proved": True,
    "coverage_review": "All named Section 3 conclusions are proved, with direct real-subspace inputs and exact matrix-law correspondence. Some Section 3 displayed intermediates use alternative proved bounds. All numbered Section 4 conclusions and the closing proofs of Theorem 1.3 and Corollaries 1.4-1.5 are proved in the concrete full-Fock circular model, with full joint Wick law, literal finite von Neumann amplification, Brown-measure existence/uniqueness, both rescaling regimes and the bounded-continuous test and scalar pressure conclusions. See section4-status.json and section4-statement-review.json for exact scope and conventions. Historical Section 3 clean-build evidence does not verify subsequently added Section 4 sources.",
    "main_theorem_parameters": ["P : PairLaw", "D : DiagonalLaw", "S : ProfileSequence"],
    "proof_method_notes": [
        "The Hermitized input is proved by actual bounded-block resolvent integration, LSI concentration, large-height contraction and holomorphic normal-family continuation",
        "The pressure lower proof uses the proved coarse permanent capacity inequality; the stronger optional Bethe-entropy interface is unnecessary",
        "Gaussian concentration is proved through normalized cubes and a central limit theorem",
        "A direct Fourier argument proves uniform fourth-power integrability and high-power integral decay, the exact concatenated projection power 2/5, the inverse-third-moment estimate (A.4), independent-difference versions, and the original square-root large-cross split"
    ],
    "proved_paper_results": [
            "Proposition A.1: exact second-moment cycle expansion for the actual reciprocal random matrix, in every finite dimension",
            "Proposition 3.1: constructed Gaussian reference law, exact matching-permanent identity, and off-focal asymptotic second-moment comparison",
            "Proposition 3.2: pressure and logarithmic moment-ratio limits for bounded log-Sobolev laws, all constructed approximations, and unbounded Gaussian laws",
            "Lemma 3.3: actual fourth-moment integrability, all-shift exponential upper bounds and the equivalent literal extended-logarithm limsup for bounded log-Sobolev and Gaussian laws, including vanishing moments",
            "Lemma 3.4 / Appendix A.2: Gaussian pressure lower bound from proved coarse permanent capacity, good-subset counts, matching-root limits, diagonal repair and optimal ellipse sampling",
            "Proposition 3.5 / Appendix A.4: nonzero-support-polynomial logarithmic integrability, Bernstein concentration, fourth centered moments of order N squared, and the exact nonzero-polynomial pressure comparison",
            "Proposition 3.6 / Appendix A.4: logarithmic transport with exponent 1/49, one constant chosen before both laws and their coupling over a common density/mixed-moment envelope, and an exact joint direct-site matrix coupling",
            "Lemma 3.7 / Appendix A.5: bounded same-support approximations preserving real covariance, coupled L2 limits for U, V, UV and the diagonal, uniform density/mixed-moment bounds, and logarithmic Sobolev inequalities",
            "Lemma A.2 / Appendix A.3: heterogeneous pair laws within one star, common-support coefficient scales, 1/24 shift-uniform and 1/48 full-scale small balls, and two-sided second-moment and variance comparison",
            "All-positive-height expected Hermitized trace convergence for bounded laws, from finite resolvent identities, concentration, covariance expansion, large-height contraction and holomorphic continuation",
            "Actual ellipse probability normalization, integral potential, interior and exterior closed formulas, scalar Dyson uniqueness, height derivative, error at most eta and normalization at infinity",
            "Fixed-positive-height expected regularized-potential convergence for all admissible laws, using proved Frobenius transport and bounded approximation",
            "Expected absolute potential convergence off the rotated focal segment and at planar almost every point, directly in the original complex-covariance coordinates",
            "Actual almost-sure weak elliptic law under arbitrary dependence across dimensions, with every analytic input discharged and general complex covariance included",
            "End of Section 3: almost-sure and mean bounded-Lipschitz convergence under arbitrary coupling and directly for the finite canonical sampling measures",
            "Empirical probability measures are continuous in matrix entries; bounded-Lipschitz distance separates Borel probability measures and metrizes weak convergence on separable metric spaces",
            "A concrete countable-product joint realization, explicit uniform variance profiles, complex Gaussian examples, and real Gaussian pair/diagonal examples on proper real supports with tau=kappa=rho",
            "Direct input laws on real support subspaces, volume-preserving orthonormal coordinate transfer, exact original matrix-law correspondence, and almost-sure/mean weak and expected-potential conclusions for the original subspace sampling model"
    ],
    "paper_result_status": {
        "Repaired trial entropy error": {
            "status": "proved for the actual good complementary trials",
            "entry_points": [
                "EllipticLaw.supported_trial_entropyCorrection_bound",
                "EllipticLaw.goodComplement_normalized_entropyCorrection_tendsto"
            ],
            "proved": "Bethe correction at most N times the largest off-diagonal entry plus total diagonal mass; normalized correction tends to zero on the actual good complementary trial matrices"
        },
        "Exact concatenated projection power": {
            "status": "proved uniformly over laws, block counts, and complex unit coefficients",
            "entry_points": [
                "EllipticLaw.concatenated_coordinate_exactPowerSmallBall",
                "EllipticLaw.concatenated_difference_coordinate_exactPowerSmallBall",
                "EllipticLaw.heterogeneous_group_projection_exactSmallBall"
            ],
            "proved": "Shift-uniform exponent 2/5 for concatenated independent coordinate blocks of dimensions one through four under common density and second-moment bounds"
        },
        "Proposition A.1": {
            "status": "proved",
            "entry_point": "EllipticLaw.secondMoment_cycle_expansion"
        },
        "Proposition 3.1 / (3.2)-(3.3)": {
            "status": "proved",
            "entry_points": [
                "EllipticLaw.gaussianReference_secondMoment",
                "EllipticLaw.gaussianReduction_actual_reference"
            ]
        },
        "Proposition 3.2": {
            "status": "proved for bounded log-Sobolev laws, constructed approximations, and Gaussian laws",
            "entry_points": ["EllipticLaw.bounded_law_pressure_and_ratio_proved", "EllipticLaw.gaussian_law_pressure_and_ratio_proved"],
            "remaining": "none"
        },
        "Lemma 3.3": {
            "status": "proved",
            "entry_points": ["EllipticLaw.bounded_law_fourthMoment_exponential_upper_proved", "EllipticLaw.gaussian_law_fourthMoment_exponential_upper_proved"],
            "proved": "Actual finite LSI fourth-moment estimate, all-positive-height expected Hermitized trace convergence, scalar Dyson potential identification and height integration",
            "remaining": "none"
        },
        "Lemma 3.4 / Appendix A.2": {
            "status": "proved",
            "proved": "Proved finite coarse permanent capacity inequality and complete good-subset, repair and optimal sampling argument",
            "entry_point": "EllipticLaw.gaussianPressureLower_proved",
            "remaining": "none for Lemma 3.4; the stronger Bethe-entropy finite inequality is retained only as an optional conditional interface"
        },
        "Proposition 3.5 uniform law-family constants": {
            "status": "proved",
            "entry_points": ["EllipticLaw.uniform_envelope_determinant_concentration", "EllipticLaw.uniform_envelope_determinant_pressure_comparison"],
            "proved": "Constants selected before the law in the common density/mixed-moment envelope on fixed supports with common tau"
        },
        "Proposition 3.5": {
            "status": "proved",
            "proved": "Log integrability and almost-sure determinant nonvanishing from a nonzero support value; concentration and (3.10) from explicit full-star small balls",
            "remaining": "none for concentration and Jensen comparison; full-star estimates are proved"
        },
        "Proposition 3.6": {
            "status": "proved uniformly over a common density and mixed-moment envelope",
            "proved": "Actual global normalized logarithmic transport, correct matrix coupling marginals, exponent 1/49",
            "remaining": "none; uniform_both_laws_site_determinant_transport chooses the constant before both laws, coupling, dimension, profile and shift"
        },
        "Lemma 3.7 / Appendix A.5": {
            "status": "proved",
            "entry_point": "EllipticLaw.boundedApproximation_theorem"
        },
        "Appendix A.3 / Lemma A.2": {
            "status": "proved for heterogeneous pair laws with common density and mixed-moment bounds",
            "proved": "Actual star representation, common two-sided second moments, full-star small balls, inverse moments and bilinear decoupling",
            "remaining": "none for Lemma A.2; heterogeneous_star_full_smallBall_uniform, heterogeneous_star_shift_smallBall_uniform and heterogeneous_star_secondMoment_twoSided_uniform"
        },
        "End of Section 3 mean bounded-Lipschitz convergence": {
            "status": "proved",
            "entry_points": ["EllipticLaw.mean_boundedLipschitz_ellipticLaw_proved", "EllipticLaw.canonical_mean_boundedLipschitz_ellipticLaw_proved"]
        },
        "Appendix (A.4) inverse third moment": {
            "status": "proved uniformly over all block laws and block counts",
            "entry_points": ["EllipticLaw.concatenated_matrix_inverse_third_bound", "EllipticLaw.concatenated_difference_matrix_inverse_third_bound", "EllipticLaw.heterogeneous_realStar_sqrt_large_cross_probability"],
            "proved": "Euclidean image inverse third moment bounded by the Frobenius inverse third power, independent differences, and the original square-root large-cross split"
        },
        "Infinite-fourth-moment input example": {
            "status": "proved",
            "entry_points": ["EllipticLaw.paretoPairLaw_U_fourthMoment_infinite", "EllipticLaw.paretoPairLaw_mixed_secondMoment", "EllipticLaw.pareto_almostSure_circularLaw"],
            "proved": "Normalized Pareto pair and diagonal inputs with bounded density, infinite individual fourth moments, mixed second moment one, and almost-sure/mean circular laws"
        },
        "Sharp focal-distance deletion": {
            "status": "proved",
            "entry_points": ["EllipticLaw.matching_distance_deletion_bound", "EllipticLaw.log_secondMoment_distance_comparison_bound", "EllipticLaw.matchingPartition_diagonal_distance_log_cost"],
            "proved": "Exact distance-to-focal-segment coefficient in matching/partition deletion, actual finite comparison, and diagonal repair"
        },
        "Coarse-to-Bethe entropy error": {
            "status": "proved",
            "entry_points": ["EllipticLaw.supported_permanent_bethe_error_lower", "EllipticLaw.profile_normalized_entropyCorrection_tendsto"],
            "proved": "Exact functional correction bounded by squared-entry sum and N times the largest trial entry; normalized correction vanishes"
        },
        "Factorial permanent capacity bound": {
            "status": "proved",
            "entry_points": ["EllipticLaw.supported_factorial_permanent_lower", "EllipticLaw.doubly_stochastic_permanent_vanDerWaerden", "EllipticLaw.uniform_profile_permanent_factorial"],
            "proved": "Exact N!/N^N capacity constant for supported doubly stochastic trials, van der Waerden inequality, and attainment by uniform matrices"
        },
        "Periodic band applications": {
            "status": "proved",
            "entry_points": ["EllipticLaw.arbitraryPeriodicBandProfileSequence", "EllipticLaw.periodicBand_almostSure_ellipticLaw", "EllipticLaw.iteratedLogBand_mean_boundedLipschitz_ellipticLaw"],
            "proved": "Symmetric stochastic periodic bands for arbitrary diverging bandwidth, with square-root and fixed iterated-logarithm examples"
        },
        "Equivalence of the two input models": {
            "status": "proved",
            "entry_points": ["EllipticLaw.reciprocalMatrix_coordinate_roundTrip_law", "EllipticLaw.realSubspaceReciprocalMatrix_roundTrip_law"],
            "proved": "Bounded-density transfer in both directions, tau/kappa preservation, recovery of original supports, and explicit real Gaussian witnesses"
        },
        "Direct real-subspace sampling model": {
            "status": "proved",
            "entry_points": ["EllipticLaw.almostSureEllipticLaw_realSubspaces", "EllipticLaw.canonical_mean_boundedLipschitz_ellipticLaw_realSubspaces", "EllipticLaw.expected_complexPotential_tendsto_realSubspaces"]
        },
        "Section 3 final assembly": {
            "status": "proved",
            "entry_points": ["EllipticLaw.pointwiseExpectedPotential_proved", "EllipticLaw.almostSureEllipticLaw_proved"],
            "proved": "All Section 3 input families discharged; actual expected-potential convergence and almost-sure weak elliptic law, including arbitrary dimension couplings and complex rotation",
            "remaining": "none"
        },
        "Lemma 2.13 supporting local-potential-to-measure argument": {
            "status": "proved for the compact probability measures used here",
            "proved": "Unconditional positive and negative local L2 controls, uniform integrability, local L1 convergence and full passage from local logarithmic potentials to weak measures"
        }
    },
    "full_section_4_proved": True,
    "section4_status": json.loads((VERIFICATION / "section4-status.json").read_text()),
    "full_section_5_proved": json.loads((VERIFICATION / "section5-status.json").read_text())["full_section_5_proved"],
    "section5_status": json.loads((VERIFICATION / "section5-status.json").read_text()),
    "abstract_operator_model_bridge": json.loads((VERIFICATION / "abstract-bridge-status.json").read_text()),
    "section3_open_goals": [],
    "open_goals": json.loads((VERIFICATION / "section5-status.json").read_text())["remaining"],
    "fulfilled_obligations": [
        "EllipticLaw.Obligations.PointwiseExpectedPotential",
        "EllipticLaw.Obligations.AlmostSureEllipticLaw"
    ],
}
(VERIFICATION / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(build_output.strip())
print(f"Audited {len(declarations)} declarations, including {len(theorems)} proved theorems.")
print("Only standard Lean foundations: " + ", ".join(sorted(axioms)))
print("No sorryAx or custom axioms. The main Section 3 elliptic-law target is proved.")
print("Section 4 requested conclusions are proved in the stated concrete circular model. See verification/section4-status.json.")

print("Section 5 requested results and examples are proved in the concrete full-Fock/Wick model." if summary["full_section_5_proved"] else "Section 5 is partial. See verification/section5-status.json for completed results and open work.")
print("Abstract ordinary-freeness equivalence, trace-log/Brown-law transfer, and Theorem 1.3 entry points are proved. See verification/abstract-bridge-status.json.")
