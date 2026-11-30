# Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz Map

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 5 of 5 proved main results (100%)** and **all 5 of 5 abstract claims (100%)** (`138` compared theorems in `Challenge.lean` / `Solution.lean`; `192/192` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 6 (existence of a primitive $T_{+1}$ cycle of every even length $L \ge 12$ and eventual periodicity of every positive odd orbit) remains explicitly open.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/c04-loops-of-every-even-length
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Ring Independent-Set Trace Formula & Unimodular Cycle Criterion (`trace_matQ_eq_indepSetSum`, `card_indepSetsCycle_eq_lucas`, `two_pow_div_trace_matQ`, `denomD_mod_two_pow`, `unimodular_criterion_even`, `unimodular_criterion_odd`, `unimodular_odd_neg_rat_fixed_point`, `paper_thm1_criterion`):** For $L \ge 2$, $\mathbf{k} \in \mathbb{Z}_{\ge 1}^L$, $S = \sum k_j$, and $Q = N_{k_L}\cdots N_{k_1}$, proves $\operatorname{tr}(Q) = I_L(\mathbf{k}) = \sum_{I \in \mathcal{I}(C_L)} 2^{L - 2\lvert I\rvert + \sum_{j \in I} k_j}$, $\lvert\mathcal{I}(C_L)\rvert = L_L$, $2^{\lceil L/2 \rceil} \mid \operatorname{tr}(Q)$, cyclic-shift and reversal invariance, and that every primitive unimodular tuple ($I_L(\mathbf{k}) = 2^S$) gives a unique positive odd primitive cycle of $T_{+1}$ for even $L$ and of $T_{-1}$ for odd $L \ge 3$ (with strictly negative $T_{+1}$ rational fixed point).
- **Global Sign Law, Per-Length Finiteness, and Unimodular Cap (`sign_law_pos`, `two_pow_sum_gt_three_pow`, `sign_law_neg`, `finite_cycles_of_length`, `carry_lemma_nat`, `carry_lemma_int`, `unimodular_sum_le`, `paper_thm2_finiteness`):** Establishes $D > 0$ and $2^S > 3^L$ for every $T_{+1}$ cycle, $D < 0$ for every $T_{-1}$ cycle, finiteness of the set of $T_{+1}$ cycles of any fixed length $L \ge 1$, and the explicit unimodular exponent bound $S(\mathbf{k}) \le L + L_L - 1$.
- **Mirror Contrast: Infinite $5$-Cycle Family for $T_{-1}$ (`eleven_dvd_two_pow_add_seven`, `mirror_five_cycle`, `mirror_infinite_five_cycles`, `paper_prop3_mirror_contrast`):** For every $K \ge 11$ with $K \equiv 1 \pmod{10}$, sets $x = (2^{K+1} + 7)/11 \equiv 5 \pmod{8}$ and proves that $(2x - 1, 1, x, x, (3x - 1)/2)$ forms a primitive $5$-cycle of $T_{-1}$ with halving pattern $(1, 1, 1, 1, K)$ and $D = -121$, yielding infinitely many primitive $5$-cycles.
- **Smallest Unimodular $12$-Cycle & Complete Unimodular Census for Even $L \le 12$ (`smallest_12_cycle`, `indepSet_12_exact_sum`, `reversal_twin_12_cycle`, `no_unimodular_even_le_10`, `unimodular_L12_classification`, `unimodular_cycles_L12_exact`, `paper_prop4_witness_12_and_census_le_12`):** Certifies inside Lean's pure kernel that no valid unimodular pattern $\mathbf{k} \in \mathbb{Z}_{\ge 1}^L$ exists for even $L \in \lbrace 2, 4, 6, 8, 10 \rbrace$, and that every unimodular $12$-cycle of $T_{+1}$ lies on one of exactly two orbits: $(768247, 3121313)$ ($S = 20$, $L_{12} = 322$ independent sets summing to $2^{20}$) or its distinct reversal twin $(1102001, 4297121)$.
- **333 Pairwise Disjoint Even-Length Unimodular Cycles Through $L = 36$ (`exists_333_pairwise_disjoint_unimodular_cycles`, `exists_primitive_unimodular_cycle_even_12_to_36`, `headline_L36_cycle`, `paper_prop5_census_36`):** Certifies 333 pairwise orbit-disjoint primitive unimodular ($D = 1$) cycles of $T_{+1}$ covering every even length $L \in \lbrace 12, 14, \dots, 36 \rbrace$, with per-length counts $2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1$, exact per-length minima, reversal-pair closure across all 308 cycles at $L = 12, \dots, 22$, and the $L = 36$ witness from $(1460685166063904419, 2328020849736368435)$ ($S = 59$, $D = 1$).

## Verification

```sh
lake build Challenge Solution
```

Conjecture 6 remains open. No human mathematician has yet refereed the proof.
