# Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz Map

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/c04-loops-of-every-even-length
- **Repository:** https://github.com/mathdiscoveries/c04-loops-of-every-even-length
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library `C04EvenLoops`, including `C04EvenLoops.PaperDraft3`). Optional audit modules (`C04EvenLoops.Verify` and `C04EvenLoops.VerifyDraft3`, each auditing all 193 public theorems and lemmas) can be built individually with `lake build <Module>`, and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against the 57 compared theorems in `comparator.json`.

## Prior Work and Antecedents

- **Richard K. Guy**, *"Unsolved Problems in Number Theory"* ([doi:10.1007/978-0-387-26677-0](https://doi.org/10.1007/978-0-387-26677-0)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Standard reference compendium on unsolved Collatz-type and recurrence problems.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
