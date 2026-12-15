# Second-moment spectral laws in Lean 4

Lean 4 formalization accompanying *A new second-moment method for spectral
measures of inhomogeneous non-Hermitian random matrices* by **Yi Han** and
**Zheye Song**.

[arXiv:2611.25547v1](https://arxiv.org/abs/2611.25547v1) ·
[Paper (PDF)](pdf/second-moment-spectral-laws.pdf) ·
[Theorem map](docs/ARXIV_2611_25547.md) ·
[Lean statements](verification/ArxivCore.lean)

## Formalized results

In all six results the largest entry of the variance profile $S_N$ tends to
zero. The independent-entry results use i.i.d. centered, unit-variance
variables satisfying the planar Dini condition (1.1). They give convergence
in probability and, under the power small-ball bound (1.2), almost sure
convergence under any coupling across dimensions. Theorem 1.2 uses the
paper's separate density, moment and covariance assumptions for reciprocal
pairs and diagonal entries.

| Paper | Result |
| --- | --- |
| [Theorem 1.1](EllipticLaw/Arxiv261125547.lean) | Circular law for doubly stochastic profiles. |
| [Theorem 1.2](EllipticLaw/Section3RealSubspaces.lean) | Almost-sure elliptic law for reciprocal pairs with symmetric doubly stochastic profiles. |
| [Theorem 1.3](EllipticLaw/Section4/MainBrownComparisonTests.lean) | Comparison of empirical spectral measures with Brown measures for general profiles with bounded average row sum and deterministic diagonal shifts with bounded mean square (1.3). |
| [Theorem 1.4](EllipticLaw/Section4/ScalarESDPressureCriteria.lean) | Under Theorem 1.3 with zero diagonal shift, weak convergence is equivalent to convergence of the normalized log permanent of $S_N+qI$ for every $q>0$. The limits [determine the radial law](EllipticLaw/Section4/FockBrownRadial.lean). |
| [Corollary 1.5](EllipticLaw/Section4/ScalarESDPressureCriteria.lean) | Under the same hypotheses as Theorem 1.4, the pressure criterion characterizes convergence to the uniform law on the unit disk. |
| [Theorem 1.6](EllipticLaw/Section5/PermanentalCircularLaw.lean) | Circular law for the zeros of the permanental polynomial under the hypotheses of Theorem 1.1. |

The proof of Theorem 1.1 combines the general comparison underlying Theorem
1.3 with the exact circular Brown measure for doubly stochastic profiles.
The [theorem map](docs/ARXIV_2611_25547.md) explains the earlier section
numbering and the weaker row-tail condition. The non-identically distributed
extension and the weighted-band example with arbitrary bounded measurable
envelopes are outside this formalization.

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Python 3.9 or later.
The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean
and Mathlib to v4.35.0.

```sh
git clone --branch main https://github.com/zheyesong/second-moment-spectral-laws-lean.git
cd second-moment-spectral-laws-lean
lake exe cache get
lake build
python3 scripts/check.py
```

The cache command downloads compiled dependencies. On machines with limited
memory, set `export LEAN_NUM_THREADS=5` before building to limit parallelism.

The [checker](scripts/check.py) builds the library, checks the main statements,
scans for proof admissions and audits axiom dependencies. It permits only
`propext`, `Classical.choice` and `Quot.sound`. See the
[verification guide](verification/README.md) for the local reports and their scope.

## Citation and license

Please cite the paper and the Git commit you used. OpenAI Codex assisted
with preparing this repository.

The [MIT License](LICENSE) covers the Lean code, verification tools and
accompanying documentation. The [article PDF](pdf/second-moment-spectral-laws.pdf)
is excluded from this license. See the [arXiv v1 record](https://arxiv.org/abs/2611.25547v1)
for its distribution terms. Dependencies retain their own licenses.
