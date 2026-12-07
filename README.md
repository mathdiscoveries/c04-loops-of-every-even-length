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

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). Optional audit modules (such as `Verify` or `Sanity`, when present) can be built individually with `lake build <Module>`, and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against `comparator.json`.

## Prior Work and Antecedents

- **Richard K. Guy**, *"Unsolved Problems in Number Theory"* (`https://doi.org/10.1007/978-0-387-26677-0`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Standard reference compendium on unsolved Collatz-type and recurrence problems.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
