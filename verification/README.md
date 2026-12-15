# Verification files

[ArxivCore.lean](ArxivCore.lean) lists the main declarations in arXiv v1 order.
Run `python3 scripts/check.py` from the repository root to check this file,
`MainStatements.lean` and the four other core files. The script regenerates
`Audit.lean` and writes the local audit results and source hashes here.

The section labels in the other checks and JSON records follow an earlier
54-page manuscript. See the [v1 correspondence](../docs/ARXIV_2611_25547.md)
for the current numbering. The statement reviews retain the earlier PDF's
filename and hash. The `*-checkpoint*` directories preserve historical Lean
checks and are outside the current audit.
