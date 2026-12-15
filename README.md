# Second-moment spectral laws in Lean 4

Lean 4 formalization accompanying *A new second-moment method for spectral
measures of inhomogeneous non-Hermitian random matrices* by **Yi Han** and
**Zheye Song**.

[arXiv:2611.25547v1](https://arxiv.org/abs/2611.25547v1) ·
[Paper (PDF)](pdf/second-moment-spectral-laws.pdf) ·
[Theorem map](docs/ARXIV_2611_25547.md) ·
[Lean statements](verification/ArxivCore.lean)

## Formalized results

The table follows arXiv v1. Each link opens the Lean source for the result.

| Paper | Result |
| --- | --- |
| [Theorem 1.1](EllipticLaw/Arxiv261125547.lean) | Circular law for doubly stochastic variance profiles whose largest entry tends to zero. |
| [Theorem 1.2](EllipticLaw/Section3RealSubspaces.lean) | Almost-sure elliptic law for correlated reciprocal pairs with symmetric doubly stochastic profiles whose largest entry tends to zero. |
| [Theorem 1.3](EllipticLaw/Section4/MainBrownComparisonTests.lean) | Comparison of empirical spectral measures with Brown measures for general profiles and deterministic diagonal shifts. |
| [Theorem 1.4](EllipticLaw/Section4/ScalarESDPressureCriteria.lean) | With zero diagonal field, convergence of the normalized log permanent at every positive shift characterizes weak convergence and [determines the radial limit](EllipticLaw/Section4/FockBrownRadial.lean). |
| [Corollary 1.5](EllipticLaw/Section4/ScalarESDPressureCriteria.lean) | The corresponding pressure criterion for the uniform law on the unit disk. |
| [Theorem 1.6](EllipticLaw/Section5/PermanentalCircularLaw.lean) | Circular law for the zeros of the permanental polynomial under the hypotheses of Theorem 1.1. |

The independent-entry results use i.i.d. centered, unit-variance variables
satisfying the planar Dini condition (1.1). The almost-sure conclusions add
the power small-ball bound (1.2). Theorem 1.2 has separate density, moment
and covariance assumptions on the reciprocal-pair model.

Lean derives Theorem 1.1 from Theorem 1.3 and the exact circular Brown measure
for doubly stochastic profiles. The [theorem map](docs/ARXIV_2611_25547.md)
explains the earlier section numbering in the code and the scope of the proofs.
The non-identically distributed extension and the weighted-band example with
arbitrary bounded measurable envelopes are outside this formalization.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Python 3. The
[toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and
Mathlib to v4.35.0.

```sh
git clone --branch main https://github.com/zheyesong/second-moment-spectral-laws-lean.git
cd second-moment-spectral-laws-lean
lake exe cache get
lake build
python3 scripts/check.py
```

The cache command downloads compiled dependencies. The [checker](scripts/check.py)
rebuilds the library, checks the main statements, scans for proof admissions
and audits 8,278 explicitly named declarations, including 6,634 theorems.
It permits only `propext`, `Classical.choice` and `Quot.sound`. It writes
`verification/summary.json`, source hashes and logs locally.

To cite this formalization, include the paper and the Git commit you used.
This repository was prepared with assistance from OpenAI Codex.
