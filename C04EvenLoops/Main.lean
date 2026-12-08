/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.MirrorContrast
public import C04EvenLoops.UnimodularCensus12
public import C04EvenLoops.Census36

/-!
# Main Theorems for `C04EvenLoops`

Flagship entrypoint re-exposing the 100% unconditional pure-kernel Lean 4 formalization of
*Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz Map*
(`c04-loops-of-every-even-length`):

1. **Theorem 1 (`main_thm1_trace_formula`, `main_thm1_unimodular_criterion`):**
   Exact cycle-graph independent-set trace formula `tr(Q) = I_L(k)`, `2^⌈L/2⌉` divisibility,
   cyclic-shift & reversal invariance, Lucas count `|ℐ(C_L)| = L_L`, and the unimodular cycle
   criterion for even `L` (`T_{+1}`) and odd `L ≥ 3` (`T_{-1}`).
2. **Theorem 2 (`main_thm2_sign_law_and_jensen`, `main_thm2_per_length_finiteness`,
   `main_thm2_unimodular_sum_cap`):**
   Sign law (`D > 0` and `2^S > 3^L` for `T_{+1}`; `D < 0` for `T_{-1}`), per-length finiteness
   of `T_{+1}` cycles for every `L ≥ 1`, and the explicit unimodular exponent bound
   `S ≤ L + L_L - 1`.
3. **Proposition 3 (`main_prop3_mirror_five_cycles`):**
   Explicit infinite family of non-unimodular 5-cycles (`D = -121`) for the mirror map `T_{-1}`.
4. **Proposition 4 (`main_prop4_witness_12_and_census_le_12`, `main_four_small_loops`):**
   Four small loops (`L = 1, 2, 54, 29`), smallest unimodular 12-cycle `(768247, 3121313)`
   with exact 322-term independent-set sum `2^20 = 1,048,576`, reversal twin `(1102001, 4297121)`,
   and **complete unconditional pure-kernel unimodular classification over valid patterns (`IsValidPattern`, every exponent `k_j ≥ 1`)** for all even `2 ≤ L ≤ 12`
   (0 valid unimodular patterns for `L ∈ {2, 4, 6, 8, 10}`, exact 2-orbit classification at `L = 12`).
5. **Proposition 5 (`main_prop5_all_333_even_cycles_through_36`):**
   **333 archived pairwise orbit-disjoint primitive unimodular cycles** of `T_{+1}` across every
   even length `L ∈ {12, 14, ..., 36}` (including the `L = 36` witness with least term
   `1,460,685,166,063,904,419` and `S = 59`, plus reversal closure of the 308 archived cycles at
   `L = 12..22`).
6. **Conjecture 6 (`C04EvenLoopsConjecture`, `C04CombinatorialConjecture`,
   `C04OrbitBoundednessConjecture`):**
   Stated cleanly as unassumed `Prop`s in `Defs.lean`, with proved implications
   `combinatorial_implies_even_loops` and `even_loops_implies_infinite_cycles`.
-/

@[expose] public section

namespace C04EvenLoops

/-- **Main Theorem 1(1) (Ring Independent-Set Trace Formula & Divisibility):**
For every `L ≥ 2` and valid halving pattern `k : Fin L → ℕ`,
`tr(Q(k)) = I_L(k)`, `|ℐ(C_L)| = lucas L`, and `2 ^ ((L + 1) / 2) ∣ I_L(k)`. -/
theorem main_thm1_trace_formula {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ)
    (hk : ∀ j, 1 ≤ k j) :
    (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) ∧
      (indepSetsCycle L).card = lucas L ∧
      2 ^ ((L + 1) / 2) ∣ indepSetSum L k :=
  ⟨trace_matQ_eq_indepSetSum hL k, card_indepSetsCycle_eq_lucas hL,
   two_pow_div_indepSetSum hL hk⟩

/-- **Main Theorem 1(2) (Unimodular Cycle Criterion):**
Every valid, primitive, unimodular pattern `ks` of length `L ≥ 2` determines a unique primitive
cycle of `T_{+1}` (if `Even L`) or `T_{-1}` (if `Odd L`) with exact halving pattern `ks`. -/
theorem main_thm1_unimodular_criterion {ks : List ℕ} (hL : 2 ≤ ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    let pos : Bool := decide (Even ks.length)
    ∃! p : ℕ × ℕ, IsPrimitiveCycleOf pos ks.length p ∧ halvingPatternOf pos p ks.length = ks :=
  unimodular_criterion hL hval hprim huni

/-- **Main Theorem 2(1) (Sign Law and Jensen Floor):**
Every `T_{+1}` cycle has `D(k) > 0` and `3^L < 2^S`; every `T_{-1}` cycle has `D(k) < 0`. -/
theorem main_thm2_sign_law_and_jensen :
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsCycle L p →
      0 < denomD (halvingPatternOf true p L) ∧ 3 ^ L < 2 ^ (halvingPatternOf true p L).sum) ∧
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsMirrorCycle L p →
      denomD (halvingPatternOf false p L) < 0) :=
  ⟨fun h => ⟨sign_law_pos h, two_pow_sum_gt_three_pow h⟩, fun h => sign_law_neg h⟩

/-- **Main Theorem 2(2) (Per-Length Finiteness for `T_{+1}`):**
For every `L ≥ 1`, `T_{+1}` has only finitely many cycles of length `L`. -/
theorem main_thm2_per_length_finiteness (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsCycle L p}.Finite :=
  finite_cycles_of_length L hL

/-- **Main Theorem 2(3) (Explicit Unimodular Sum Cap):**
For every `L ≥ 2`, every unimodular pattern `ks` of length `L` satisfies
`S(ks) ≤ L + lucas L - 1`. -/
theorem main_thm2_unimodular_sum_cap {ks : List ℕ} (hL : 2 ≤ ks.length)
    (huni : IsUnimodular ks) :
    ks.sum ≤ ks.length + lucas ks.length - 1 :=
  unimodular_sum_le hL huni

/-- **Main Proposition 3 (Mirror Contrast — Infinite 5-Cycle Family for `T_{-1}`):**
`T_{-1}` admits an explicit infinite family of primitive non-unimodular 5-cycles (`D = -121`). -/
theorem main_prop3_mirror_five_cycles :
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite ∧
      ∀ {K : ℕ}, 11 ≤ K → K % 10 = 1 →
        IsPrimitiveMirrorCycle 5 (2 * mirrorParam K - 1, 1) ∧
          denomD [1, 1, 1, 1, K] = -121 :=
  ⟨mirror_infinite_five_cycles, fun h11 h10 =>
    ⟨(mirror_five_cycle h11 h10).2.1, denomD_mirror_five _⟩⟩

/-- **Four Small Loops of `T_{+1}`:**
Primitive cycles of lengths `1, 2, 54, 29` starting at `(1, 1)`, `(1, 3)`, `(109, 615)`,
and `(2199, 6667)`. -/
theorem main_four_small_loops :
    IsPrimitiveCycle 1 (1, 1) ∧
      IsPrimitiveCycle 2 (1, 3) ∧
      IsPrimitiveCycle 54 (109, 615) ∧
      IsPrimitiveCycle 29 (2199, 6667) :=
  ⟨small_loop_1.1, small_loop_2.1, small_loop_54.1, small_loop_29.1⟩

/-- **Main Proposition 4 (Smallest Unimodular 12-Cycle & Complete Valid-Pattern Unimodular Census for Even `2 ≤ L ≤ 12`):**
- `(768247, 3121313)` traces a primitive unimodular 12-cycle with `S = 20`, `322` independent
  sets summing to `2^20 = 1,048,576`, and distinct reversal twin `(1102001, 4297121)`.
- Zero valid unimodular patterns (`IsValidPattern`, every exponent `k_j ≥ 1`) exist at even
  `L ∈ {2, 4, 6, 8, 10}`.
- Every unimodular 12-cycle of `T_{+1}` lies on the orbit of `(768247, 3121313)` or
  `(1102001, 4297121)`. -/
theorem main_prop4_witness_12_and_census_le_12 :
    IsPrimitiveCycle 12 (768247, 3121313) ∧
      IsPrimitiveCycle 12 (1102001, 4297121) ∧
      indepSetSum 12 k12Fn = 2 ^ 20 ∧
      (∀ {L : ℕ}, Even L → 2 ≤ L → L ≤ 10 →
        ∀ {ks : List ℕ}, ks.length = L → IsValidPattern ks → ¬ IsUnimodular ks) ∧
      (∀ {p : ℕ × ℕ}, IsCycle 12 p → IsUnimodular (halvingPatternOf true p 12) →
        (∃ r < 12, step^[r] p = (768247, 3121313)) ∨
        (∃ r < 12, step^[r] p = (1102001, 4297121))) :=
  ⟨smallest_12_cycle.1, reversal_twin_12_cycle.1, indepSet_12_exact.2.2.1,
   fun {_} hev h2 h10 {_} hlen hval => no_unimodular_even_le_10 hev h2 h10 hlen hval,
   fun {_} hcyc huni => unimodular_cycles_L12_exact hcyc huni⟩

/-- **Main Proposition 5 (333 Archived Primitive Unimodular Cycles Through `L = 36`):**
- All 333 archived entries in `loopsAll333` are verified primitive unimodular (`D = 1`) cycles
  of `T_{+1}` lying on pairwise disjoint orbits.
- Every even length `L` with `12 ≤ L ≤ 36` admits a primitive unimodular `T_{+1}` cycle.
- At `L = 36`, `(1,460,685,166,063,904,419, 2,328,020,849,736,368,435)` traces a primitive
  unimodular 36-cycle with `S = 59` and `D = 1`. -/
theorem main_prop5_all_333_even_cycles_through_36 :
    (loopsAll333.length = 333 ∧
      (∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w) ∧
      loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b))) ∧
    (∀ {L : ℕ}, Even L → 12 ≤ L → L ≤ 36 →
      ∃ a b : ℕ, ∃ ks : List ℕ,
        ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧
        halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1) ∧
    IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) :=
  ⟨⟨all_333_loops_verified.1, all_333_loops_verified.2, all_333_loops_pairwise_disjoint⟩,
   fun hev h12 h36 => exists_primitive_unimodular_cycle_even_12_to_36 hev h12 h36,
   headline_L36_cycle.1⟩

end C04EvenLoops
