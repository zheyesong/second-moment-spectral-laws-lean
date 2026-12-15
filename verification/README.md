# Verification

Run `python3 scripts/check.py` from the repository root after following the
[build instructions](../README.md#build-and-verify).

The checker invalidates the previous `summary.json` and `source-sha256.json`
at startup. A successful run writes fresh input hashes and publishes the
summary last. On failure, use the exit code and the diagnostic for that step.
Individual logs from steps the run did not reach may be older.

- [ArxivCore.lean](ArxivCore.lean) checks the declarations in the
  [v1 theorem map](../docs/ARXIV_2611_25547.md). The other core files and
  [MainStatements.lean](MainStatements.lean) check additional interfaces.
- [Audit.lean](Audit.lean) is regenerated from explicitly named declarations.
  Each name must have exactly one Lean axiom report in `axioms.log`.
- [LoadedModules.lean](LoadedModules.lean) compares the imported modules with
  the source tree and checks closed types and transitive axiom dependencies
  by defining module, including private and generated constants. The count
  in `loaded-modules.log` includes the root module.
- Both audits allow only `propext`, `Classical.choice` and `Quot.sound`.
  The build uses Lake's normal warning policy. The summary counts warning
  messages separately.

## Mathematical scope

The summary reports the checks that ran. A Lean type check does not establish
that a statement matches a manuscript or that a section is complete.
The [elliptic-law notes](section3-notes.json), status files and statement reviews
record the mathematical interpretation under the earlier manuscript's numbering.
The checker cross-checks the status indexes against source counts and declaration
names. The statements of coverage in these files come from the original reviews.

The earlier manuscript's filename and hash in the reviews refer to the
54-page draft. The [bundled paper](../pdf/second-moment-spectral-laws.pdf) is
arXiv v1. The `*-checkpoint*` directories preserve historical checks and progress
comments from intermediate snapshots and are outside the current audit.

Run `python3 -m unittest scripts.test_check` for the checker's regression tests.
