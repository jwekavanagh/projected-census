# v2 verification report

**Finding.** The project replay passed in the stated fixed-machine model. All nine numbered items and the forced-label appendix have a correspondence to the audited declarations. This is a technical check for academic review, with no independent human peer review or assertion of novelty. No unconditional comparator or resolution of P versus NP follows.

## Evidence and identity

The accompanying Git commit is the release identifier. The detached certification report binds that identifier to the archive and bundle digests, avoiding a self-referential hash. The build inputs in [manifest.json](manifest.json) have index SHA-256 83c4e81ce21600abd96861995913c0f79add6d7d7fc771e2c2cbb310d1b5c73e. The editable manuscript, PDF, HTML, lockfile, per-declaration inventory, registry projection and verification scripts are covered by SHA256SUMS. Lean project sources correspond to research commit bf5b42655d7c58ce202905c2a72f39a0e6c2b9fb.

On 17 December 2026, the guarded download fetched nine pinned Git checkouts and 9,133 external cache files into a fresh directory. Setup took 595 seconds. An initial build with a broad tactic import stopped in Field at 2.999 GiB available commit. The guard and failure logs were retained in the research workspace. Field, Span and Tower now import only the needed Ring and LinearCombination tactic modules in place of that broad import. Their proof bodies did not change. The successful run started again with an empty project library, using only the newly downloaded external dependencies.

| Check | Observed result |
|---|---|
| Lean 4.37.0-rc1, one thread | 399 modules and root entry point passed |
| Successful guarded processes after setup | 407, all exit zero, 2,168.76 seconds summed |
| Maximum job commit and minimum available reserve | 4.222 GiB and 4.128 GiB |
| Safe declarations | 10,247 including 6,900 theorem constants |
| Transitive axioms | 3,632 empty sets, all others subsets of propext, Classical.choice and Quot.sound |
| Proof graph | 25,214 edges between theorem constants, acyclic |
| Registered names | 3,123 with dependencies extracted through local helpers |
| Correspondence | 85 overlapping ranges, 176 lines, 302 distinct declarations |
| Regression checks | Nine true Lean evaluations and nine Python tests |
| PDF | 14 pages, 36,660 normalized characters matched the source with pypdf 7.4.0 |

The successful run had 159 warning markers, including deprecated tactics, unused arguments, style and typeclass reducibility guidance. No process wrote to stderr. The checks reject unapproved axioms including sorryAx. The first 10,243 declaration records match the pre-integration inventory by name, module, kind and axiom set. The four additions are CensusReview.UnaryPadded and its three theorems. The inventory includes generated safe helpers. It excludes unsafe compiler artifacts. The graph checks project references in elaborated types and values. It stops at theorem boundaries for the proof graph, since recursive definitions and inductive types are not themselves cycles of theorem assumptions. External dependencies are outside this local graph but their axiom contributions are included transitively.

## Mathematical scope

1. Section 3 excludes the unit divisor. The finite test checks degrees one through eight and demonstrates failure of the unit-inclusive test. The formal modulus search uses products of lower degree, with a separately proved cost. The prose tower construction and the formal recurrence achieve the same required field interface.
2. Appendix A.2 tries all positive arities up to a logarithmic bound and joins their lists. Only one arity needs the cover guarantee. The cover is clocked even on wrong trials. The test suite includes spurious early replies, the long-branch equality case and a nonmultiple of four where rounding the exponent first would give the wrong cap. ArbitraryCover.decoder supplies the stronger one-good-arity statement.
3. The main theorem uses threshold exclusion on tuples with repetition and the padded implication uses distinct equal-length strings. CensusReview.direct proves the unary schedule version with a separate coefficient and machine for each NP language. CensusReview.alternative uses the forced cover. The elaborated paths through the forced cover include root extraction, short-branch survival and witness reconstruction without the direct prefix inclusion theorem. No existence hypothesis becomes a conclusion.
4. The fixed table, stack semantics, explicit clock, serialization, SAT syntax, Cook reduction, construction and witness result are formal. The manuscript's bridge to tapes, conventional encoding changes and exact comparison of prose with types are mathematical arguments outside Lean. The saved-table algorithm's physical call count is a prose estimate. The machine recomputes deterministic stages and charges that work. No tape-level simulation, oracle transfer, external citation, priority or optimality claim is certified by the kernel.

Read [CORRESPONDENCE.md](CORRESPONDENCE.md) with §§7–8 of the manuscript. See [README.md](README.md) for trusted inputs and reproduction, and [NOTICE](NOTICE) for the author's grants. The original extraction and earlier audit remain preserved separately. Their historical numbering is not the release index.
