# Projected Census v2

James W. E. Kavanagh, *Deterministic SAT Reconstruction from Logarithmic Membership Comparability via Projected Enumeration*

[alphaXiv preprint](https://www.alphaxiv.org/abs/2612.sat-reconstruction-projected-enumeration) · [DOI: 10.83249/ymme-ed63](https://doi.org/10.83249/ymme-ed63) · [Citation](#citation)

Read the [paper](Projected-Census-v2.pdf), [HTML](Projected-Census-v2.html) or [editable source](manuscript.txt). The [correspondence](CORRESPONDENCE.md) covers the main text and both appendix branches. The formal conclusion is an equivalence and conditional transfers. It supplies no unconditional comparator and does not resolve P versus NP. No independent human peer review is claimed.

## Reproduce on Windows x86-64

Use a new short directory, preserve bytes, and run one job at a time. Install Git, Python 3.14.3 and elan on PATH. The reference system used the pinned Lean toolchain, with Lake 5.0.0-src+0b77e12. Start with an offline integrity and regression check. Run these commands from the extracted root.

    python -X utf8 -B verify.py
    elan toolchain install leanprover/lean4:v4.37.0-rc1
    python -X utf8 -B fetch.py
    python -X utf8 -B verify.py --replay

The download needs network access. fetch.py requires absent package and Mathlib cache directories. It sets a fresh cache location, uses the nine Git revisions in lake-manifest.json and checks HEAD and tracked cleanliness. Mathlib is pinned to 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Keep the lockfile unchanged. The toolchain, operating system, Git transport and compiled upstream cache are trusted. The check does not rebuild the compiler or prove equivalence of prebuilt external artifacts to their upstream sources.

replay.py checks the input digests and import order, sets LEAN_PATH to an empty output library and pinned dependencies, and calls lean -j1 for each of 399 modules and Research.lean. The unary proofs are in the imported module ProjectedCensusFV2UnaryPadded. Two Lean.collectAxioms passes cover safe declarations, including private helpers. Graph.lean reads types and values from the resulting module data. graph.py checks the theorem graph through intervening definitions and the registered references. It tests that the alternative proof uses the long and short decoders without relying on the direct prefix inclusion theorem.

The Windows guard limits job commit to 5 GiB with 3 GiB each of physical and commit reserve. Each child has a 30-minute limit. Allow at least an hour overall. See the printed .lake/checks directory for stdout, stderr and guard records. A nonzero exit or interrupted run leaves verification incomplete. Preserve failed directories. For another project build run the replay command again, which allocates another empty library. Use a new extraction for another fresh dependency download.

Success requires a zero exit and the final message “Clean results match the v2 release inventory and dependencies.” Timing and memory observations vary. The offline test compares rendered HTML with the source and resolves the named references. To render again, run python -X utf8 -B render.py and print the result with Chrome using CSS page size, default scale and browser headers disabled. The optional check_pdf.py requires pypdf 7.4.0. It checks normalized text and pagination markers. Browser and font versions may affect rendering.

## Read the evidence

- [Summary](summary.json), [guard ledger](guards.json) and [setup pins](setup/pins.txt)
- [Safe declarations](declarations.tsv) with kind, registry ID where available and transitive axioms. A dash means no entry. baseline.tsv is the pre-integration comparison inventory.
- [Registry](registry.json) with stable IDs and references extracted from compiled declarations. [Proof edges](proofs.json) point from each theorem to the next reachable theorems. [Selected closures](paths.json) also include intermediate definitions.
- [Scope and evidence](REPORT.md), [licenses](NOTICE) and [attribution](ATTRIBUTION.md)

The internal SHA256SUMS covers every payload file except itself. Compare the external archive or Git commit digest against an independently retained value before relying on the internal checks. Release tag `pc-fv2-v2`. No tag or publication is part of the reproduction.

## Citation

Cite the preprint for the mathematical results. For the verification software, see [CITATION.cff](CITATION.cff).

```bibtex
@misc{kavanagh2026sat,
  author = {Kavanagh, James W. E.},
  title = {{Deterministic SAT Reconstruction from Logarithmic Membership Comparability via Projected Enumeration}},
  year = {2026},
  publisher = {alphaXiv},
  note = {Preprint},
  doi = {10.83249/ymme-ed63},
  url = {https://www.alphaxiv.org/abs/2612.sat-reconstruction-projected-enumeration}
}
```
