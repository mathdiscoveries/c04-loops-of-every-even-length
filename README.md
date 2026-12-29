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

- **Richard K. Guy**, *"Unsolved Problems in Number Theory"* (`https://doi.org/10.1007/978-0-387-26677-0`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Standard reference compendium on unsolved Collatz-type and recurrence problems (bibliographic record only).
- **Dean Clark**, *"Second order difference equations related to the Collatz 3n+1 conjecture"*, *J. Difference Equ. Appl.* 1 (1995), no. 1, 73–85 (`https://doi.org/10.1080/10236199508808008`) — Related second-order Collatz-type difference equations (distinct parity-branched rule; bibliographic record only).
- **A. M. Amleh, E. A. Grove, C. M. Kent, and G. Ladas**, *"On some difference equations with eventually periodic solutions"*, *J. Math. Anal. Appl.* 223 (1998), no. 1, 196–215 (`https://doi.org/10.1006/jmaa.1998.5971`) — Sixteen parity-branched second-order Collatz-type difference equations (abstract/bibliographic summary only).
- **Dean Clark**, *"Periodic solutions of arbitrary length in a simple integer iteration"*, *Adv. Difference Equ.* 2006 (2006), 1–10 (`https://doi.org/10.1155/ade/2006/35847`) — Second-order ceiling-based integer iteration admitting arbitrarily long periodic solutions (abstract only).
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography, II (2000–2009)"*, Preprint (2006), `arXiv:math/0608208` — Annotated bibliography summarizing generalized second-order Collatz-type difference equations (excerpt/abstract only).
- **Doron Zeilberger**, *"Teaching the computer how to discover(!) and then prove(!!) (all by itself(!!!)) analogs of Collatz's notorious 3x+1 conjecture"*, Preprint (2009), `arXiv:0903.4050` — Automated proof methods for parity-branched two-dimensional Collatz analogues (abstract/summary only).
- **Richard K. Guy, Tanya Khovanova, and Julian Salazar**, *"Conway's subprime Fibonacci sequences"*, *Math. Mag.* 87 (2014), no. 5, 323–337 (`https://doi.org/10.4169/math.mag.87.5.323`, `arXiv:1207.5099`) — Two-term Fibonacci-type sequence with prime division (abstract only).
- **Brandon Avila and Tanya Khovanova**, *"Free Fibonacci sequences"*, Preprint (2014), `arXiv:1403.4614` — $n$-free Fibonacci sequences dividing sums by maximal powers of $n$ (abstract only).
- **Candace M. Kent**, *"A modified second-order Collatz equation as a mathematical model of bipolar disorder"*, *Springer Proc. Math. Stat.* (2020), 153–166 (`https://doi.org/10.1007/978-3-030-56323-3_13`) — Modified Amleh–Grove–Kent–Ladas second-order Collatz equation (abstract only).
- **John L. Simons**, *"Cycles of higher-order Collatz sequences"*, *Notes Number Theory Discrete Math.* 28 (2022), no. 1, 48–63 (`https://doi.org/10.7546/nntdm.2022.28.1.48-63`) — Higher-order Collatz recurrence $x_{n+1} = (x_n + 2x_{n-1} + q)/2$ (abstract and landing page only).
- Steffen Kionke, "A geometric approach to divergent points of higher dimensional Collatz mappings" ([arXiv:1511.05893](https://arxiv.org/abs/1511.05893)).
- Danylo Radchenko, Fernando Rodriguez Villegas, "Independence Polynomials and Hypergeometric Series" ([arXiv:1908.11231](https://arxiv.org/abs/1908.11231)).
- Todd Hildebrant, "Transfer Operators and Independence Polynomials for Strong Powers of Circulant Graphs" ([arXiv:2604.14416](https://arxiv.org/abs/2604.14416)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
