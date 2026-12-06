/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic

@[expose] public section

namespace C04EvenLoops

theorem step_iterate_mod_of_cycle {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) (n : ℕ) : step^[n % L] p = step^[n] p := by
  sorry

/-- Two primitive cycles of `T_{+1}` with distinct minimal periods OR distinct minimum elements lie on completely disjoint orbits. -/
theorem orbits_disjoint_of_ne_min_or_len {L₁ L₂ : ℕ} {p₁ p₂ : ℕ × ℕ} (h1 : IsPrimitiveCycle L₁ p₁) (hm1 : ∀ j < L₁, p₁.1 ≤ (step^[j] p₁).1) (h2 : IsPrimitiveCycle L₂ p₂) (hm2 : ∀ j < L₂, p₂.1 ≤ (step^[j] p₂).1) (hne : L₁ ≠ L₂ ∨ p₁.1 ≠ p₂.1) : ¬ SameOrbit p₁ p₂ := by
  sorry

theorem checkLoopWitness_sound {w : LoopWitness} (h : checkLoopWitness w = true) : IsVerifiedUnimodularLoop w := by
  sorry

theorem lexLtBool_iff (w₁ w₂ : LoopWitness) : lexLtBool w₁ w₂ = true ↔ witnessLexLt w₁ w₂ := by
  sorry

theorem witnessLexLt_trans {w₁ w₂ w₃ : LoopWitness} (h12 : witnessLexLt w₁ w₂) (h23 : witnessLexLt w₂ w₃) : witnessLexLt w₁ w₃ := by
  sorry

theorem isLexSorted_append : ∀ (l₁ l₂ : List LoopWitness), isLexSorted l₁ = true → isLexSorted l₂ = true → isLexSortedBoundary l₁ l₂ = true → isLexSorted (l₁ ++ l₂) = true := by
  sorry

theorem checkLexChunks_sound : ∀ cs : List (List LoopWitness), checkLexChunks cs = true → isLexSorted cs.flatten = true := by
  sorry

theorem isLexSorted_pairwise : ∀ ws : List LoopWitness, isLexSorted ws = true → ws.Pairwise witnessLexLt := by
  sorry

theorem chunksAll333_flatten : chunksAll333.flatten = loopsAll333 := by
  sorry

theorem check_loopsAll333_bool : loopsAll333.all checkLoopWitness = true := by
  sorry

theorem loopsAll333_length : loopsAll333.length = 333 := by
  sorry

/-- Every one of the 333 entries in `loopsAll333` is a verified primitive unimodular (`D = 1`) even-length cycle of `T_{+1}` with exact minimum element `w.a` and `3 ^ w.len < 2 ^ w.sum`. -/
theorem all_333_loops_verified : loopsAll333.length = 333 ∧ ∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w := by
  sorry

/-- All 333 archived verified loops in `loopsAll333` lie on pairwise disjoint orbits of `T_{+1}`. -/
theorem all_333_loops_pairwise_disjoint : loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b)) := by
  sorry

/-- **Proposition 5 (Existence Across Every Even Length `12 ≤ L ≤ 36`):** For every even integer `L` with `12 ≤ L ≤ 36`, `T_{+1}` admits a primitive unimodular (`D = 1`) cycle of exact minimal period `L`. -/
theorem exists_primitive_unimodular_cycle_even_12_to_36 {L : ℕ} (hev : Even L) (h12 : 12 ≤ L) (h36 : L ≤ 36) : ∃ a b : ℕ, ∃ ks : List ℕ, ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧ halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1 := by
  sorry

/-- **Proposition 5 (Headline `L = 36` Witness):** Starting from `(1,460,685,166,063,904,419, 2,328,020,849,736,368,435)`, `T_{+1}` traces a primitive unimodular 36-cycle with pattern `k36`, `S = 59`, `D = 1`, `3^36 < 2^59`, and minimum element `1,460,685,166,063,904,419`. -/
theorem headline_L36_cycle : IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧ halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧ k36.sum = 59 ∧ IsUnimodular k36 ∧ denomD k36 = 1 ∧ 3 ^ 36 < 2 ^ 59 ∧ (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1) := by
  sorry

theorem loops22_length : loops22.length = 172 := by
  sorry

/-- Exact per-length archived loop counts `[2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]` and bucket head coordinates matching Table 1 (attained archive minima are proved in `paper_prop5_census_36`). -/
theorem table1_verified_counts_and_mins : ([loops12.length, loops14.length, loops16.length, loops18.length, loops20.length, loops22.length, loops24.length, loops26.length, loops28.length, loops30.length, loops32.length, loops34.length, loops36.length] = [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]) ∧ ([loops12.head?.map (·.a), loops14.head?.map (·.a), loops16.head?.map (·.a), loops18.head?.map (·.a), loops20.head?.map (·.a), loops22.head?.map (·.a), loops24.head?.map (·.a), loops26.head?.map (·.a), loops28.head?.map (·.a), loops30.head?.map (·.a), loops32.head?.map (·.a), loops34.head?.map (·.a), loops36.head?.map (·.a)] = [some 768247, some 7051559, some 73102551, some 729551789, some 7177273775, some 62398364703, some 918725920319, some 10991570958047, some 148176299432591, some 2042530046742771, some 8934629109185893, some 57655742904218627, some 1460685166063904419]) := by
  sorry

theorem checkRevPartnersAux_sound (ws : List LoopWitness) : ∀ (cur : List LoopWitness) (wits : List (ℕ × ℕ)), checkRevPartnersAux ws cur wits = true → ∀ w ∈ cur, ∃ u ∈ ws, IsCyclicShift w.ks.reverse u.ks := by
  sorry

theorem mem_loops22_of_getLoops22Chunk {cidx : ℕ} {u : LoopWitness} (hu : u ∈ getLoops22Chunk cidx) : u ∈ loops22 := by
  sorry

theorem checkRev22Chunk_sound : ∀ (cur : List LoopWitness) (wits : List (ℕ × ℕ × ℕ)), checkRev22Chunk cur wits = true → ∀ w ∈ cur, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks := by
  sorry

/-- **Proposition 5 (Reversal Closure of the 308 Archived Cycles at `L = 12..22`):** For every `L ∈ {12, 14, 16, 18, 20, 22}`, every archived unimodular loop `w ∈ loopsL` has its pattern reversal cyclically equivalent to a loop `u ∈ loopsL`. -/
theorem reversal_closure_12_to_22 : (loops12.length + loops14.length + loops16.length + loops18.length + loops20.length + loops22.length = 308) ∧ (∀ w ∈ loops12, ∃ u ∈ loops12, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops14, ∃ u ∈ loops14, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops16, ∃ u ∈ loops16, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops18, ∃ u ∈ loops18, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops20, ∃ u ∈ loops20, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops22, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks) := by
  sorry

/-- Exact classification of all 16 length-2 patterns `(k₁, k₂) ∈ {1, 2, 3, 4}^2` (Section 2): a pattern `[k₁, k₂]` realizes a `T_{+1}` cycle of length 2 iff `(k₁, k₂) ∈ {(1, 3), (2, 2), (3, 1)}`. -/
theorem length2_small_patterns_classification {k₁ k₂ : ℕ} (h1lo : 1 ≤ k₁) (h1hi : k₁ ≤ 4) (h2lo : 1 ≤ k₂) (h2hi : k₂ ≤ 4) : (∃ p : ℕ × ℕ, IsCycle 2 p ∧ halvingPatternOf true p 2 = [k₁, k₂]) ↔ (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 2 ∧ k₂ = 2) ∨ (k₁ = 3 ∧ k₂ = 1) := by
  sorry

theorem matQ_eq_matListProd (ks : List ℕ) : matQ ks = matListProd (ks.map matN) := by
  sorry

theorem matListProd_ofFn_apply {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℤ) (r c : Fin 2) : (matListProd (List.ofFn A)) r c = ∑ s ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter (fun s => s 0 = c ∧ s (Fin.last n) = r), ∏ j : Fin n, A j (s j.succ) (s j.castSucc) := by
  sorry

theorem succFin_prevFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : succFin hL (prevFin hL i) = i := by
  sorry

theorem prevFin_succFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : prevFin hL (succFin hL i) = i := by
  sorry

theorem succFin_injective {L : ℕ} (hL : 2 ≤ L) : Function.Injective (succFin hL) := by
  sorry

theorem matListProd_ofFn_trace {L : ℕ} (hL : 2 ≤ L) (A : Fin L → Matrix (Fin 2) (Fin 2) ℤ) : (matListProd (List.ofFn A)).trace = ∑ t : Fin L → Fin 2, ∏ j : Fin L, A j (t j) (t (prevFin hL j)) := by
  sorry

/-- **Theorem 1(1), Equation (2):** For every `L ≥ 2` and `k : Fin L → ℕ`, the trace of `Q(k) = N_{k_L} ⋯ N_{k_1}` equals the ring independent-set sum `I_L(k) = ∑_{I ∈ ℐ(C_L)} 2^{L - 2|I| + ∑_{j ∈ I} k_j}`. -/
theorem trace_matQ_eq_indepSetSum {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) : (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) := by
  sorry

/-- Every term in `I_L(k)` is divisible by `2 ^ ⌈L / 2⌉` when `k_j ≥ 1`. -/
theorem two_pow_div_indepSetSum {L : ℕ} (hL : 2 ≤ L) {k : Fin L → ℕ} (hk : ∀ j, 1 ≤ k j) : 2 ^ ((L + 1) / 2) ∣ indepSetSum L k := by
  sorry

/-- Divisibility of `tr(Q)` by `2 ^ ⌈L / 2⌉`. -/
theorem two_pow_div_trace_matQ {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) : (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace := by
  sorry

theorem length_le_sum_of_valid : ∀ {ks : List ℕ}, IsValidPattern ks → ks.length ≤ ks.sum := by
  sorry

/-- Congruence `D(k) ≡ (-1)^L (mod 2 ^ ⌈L / 2⌉)`. -/
theorem denomD_mod_two_pow {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) : (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length := by
  sorry

/-- `tr(Q(k))` is invariant under arbitrary cyclic shifts. -/
theorem trace_matQ_rotate (ks : List ℕ) (r : ℕ) : (matQ (ks.rotate r)).trace = (matQ ks).trace := by
  sorry

theorem denomD_rotate (ks : List ℕ) (r : ℕ) : denomD (ks.rotate r) = denomD ks := by
  sorry

theorem isUnimodular_rotate (ks : List ℕ) (r : ℕ) : IsUnimodular (ks.rotate r) ↔ IsUnimodular ks := by
  sorry

/-- `I_L(k)` is invariant under reversing `k`. -/
theorem indepSetSum_reverse {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) : indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k := by
  sorry

/-- `tr(Q(k))` is invariant under reversing `k`. -/
theorem trace_matQ_reverse (ks : List ℕ) : (matQ ks.reverse).trace = (matQ ks).trace := by
  sorry

theorem denomD_reverse (ks : List ℕ) : denomD ks.reverse = denomD ks := by
  sorry

theorem isUnimodular_reverse (ks : List ℕ) : IsUnimodular ks.reverse ↔ IsUnimodular ks := by
  sorry

/-- Exact 4-matrix swap identity from Section 4.2: `N_k N_3 N_1 N_j = N_{k-1} N_1 N_3 N_{j+1}` for all `j ≥ 1, k ≥ 2`. -/
theorem matN_four_swap {j k : ℕ} (hk : 2 ≤ k) : matN k * matN 3 * matN 1 * matN j = matN (k - 1) * matN 1 * matN 3 * matN (j + 1) := by
  sorry

theorem card_indepSetsPath (m : ℕ) : (indepSetsPath m).card = Nat.fib (m + 2) := by
  sorry

/-- For every `L ≥ 2`, the number of independent sets of the cycle graph `C_L` is `lucas L`. -/
theorem card_indepSetsCycle_eq_lucas {L : ℕ} (hL : 2 ≤ L) : (indepSetsCycle L).card = lucas L := by
  sorry

theorem matQQ_eq_map_int (ks : List ℕ) : matQQ ks = (matQ ks).map (Int.cast : ℤ → ℚ) := by
  sorry

theorem trace_matQQ (ks : List ℕ) : (matQQ ks).trace = ((matQ ks).trace : ℚ) := by
  sorry

theorem det_matQQ (ks : List ℕ) : (matQQ ks).det = (-1 : ℚ) ^ ks.length * (2 : ℚ) ^ ks.sum := by
  sorry

theorem matP_nil : matP [] = 1 := by
  sorry

theorem matP_cons (k : ℕ) (ks : List ℕ) : matP (k :: ks) = matP ks * (((2 : ℚ) ^ k)⁻¹ • matNQ k) := by
  sorry

theorem trace_matP (ks : List ℕ) : (matP ks).trace = ((matQ ks).trace : ℚ) / (2 : ℚ) ^ ks.sum := by
  sorry

theorem det_matP (ks : List ℕ) : (matP ks).det = (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum := by
  sorry

/-- Determinant of `I - P(k)` equals `D(k) / 2^S`. -/
theorem det_one_sub_matP (ks : List ℕ) : (1 - matP ks).det = (denomD ks : ℚ) / (2 : ℚ) ^ ks.sum := by
  sorry

theorem forwardStepQ_apply (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) : forwardStepQ k c v = ![v 1, (2 * v 1 + v 0 + c) / (2 : ℚ) ^ k] := by
  sorry

theorem forwardWalkQ_eq_affine (ks : List ℕ) (c : ℚ) (v : Fin 2 → ℚ) : forwardWalkQ ks c v = (matP ks).mulVec v + c • transVecQ ks := by
  sorry

/-- Every entry of `matQQ ks` is nonnegative. -/
theorem matQQ_nonneg (ks : List ℕ) (i j : Fin 2) : 0 ≤ matQQ ks i j := by
  sorry

/-- For `L ≥ 2`, every entry of `matQQ ks` is strictly positive. -/
theorem matQQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) : 0 < matQQ ks i j := by
  sorry

/-- For `L ≥ 2`, every entry of `matP ks` is strictly positive. -/
theorem matP_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) : 0 < matP ks i j := by
  sorry

/-- Every entry of `transVecQ ks` is nonnegative. -/
theorem transVecQ_nonneg (ks : List ℕ) (i : Fin 2) : 0 ≤ transVecQ ks i := by
  sorry

/-- For `L ≥ 2`, every entry of `transVecQ ks` is strictly positive. -/
theorem transVecQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i : Fin 2) : 0 < transVecQ ks i := by
  sorry

theorem backwardStepZ_eq_affine (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) : backwardStepZ k c v = (matM k).mulVec v - c • ![1, 0] := by
  sorry

theorem backwardWalkZ_eq_affine (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) : backwardWalkZ ks c v = (matMProd ks).mulVec v + backwardTransZ ks c := by
  sorry

theorem forwardStepQ_backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) : forwardStepQ k (c : ℚ) (fun i => (backwardStepZ k c v i : ℚ)) = fun i => (v i : ℚ) := by
  sorry

theorem forwardWalkQ_backwardWalkZ (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) : forwardWalkQ ks (c : ℚ) (fun i => (backwardWalkZ ks c v i : ℚ)) = fun i => (v i : ℚ) := by
  sorry

theorem matM_mul_matP_single (k : ℕ) : (matM k).map (Int.cast : ℤ → ℚ) * (((2 : ℚ) ^ k)⁻¹ • matNQ k) = 1 := by
  sorry

theorem matMProd_mul_matP (ks : List ℕ) : (matMProd ks).map (Int.cast : ℤ → ℚ) * matP ks = 1 := by
  sorry

/-- Under `IsUnimodular ks`, `det (1 - M) = 1` in `ℤ`, so `1 - M ∈ SL_2(ℤ)`. -/
theorem det_one_sub_matMProd_of_unimodular {ks : List ℕ} (huni : IsUnimodular ks) : (1 - matMProd ks).det = 1 := by
  sorry

/-- Explicit Cayley-Hamilton inverse for unimodular `ks`: `(1 - P) * ((-1)^L • Q) = 1`. -/
theorem one_sub_matP_mul_cayley_inv {ks : List ℕ} (huni : IsUnimodular ks) : (1 - matP ks) * (((-1 : ℚ) ^ ks.length) • matQQ ks) = 1 := by
  sorry

/-- Bridge between iterating `stepOf pos` and `forwardWalkQ` along the actual halving pattern. -/
theorem stepOf_iterate_eq_forwardWalkQ (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) : (fun i : Fin 2 => if i = 0 then (((stepOf pos)^[n] p).1 : ℚ) else (((stepOf pos)^[n] p).2 : ℚ)) = forwardWalkQ (halvingPatternOf pos p n) (signInt pos : ℚ) (fun i : Fin 2 => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) := by
  sorry

/-- Any cycle of `T_c` yields a fixed point of `forwardWalkQ` for its halving pattern. -/
theorem cycle_fixed_point_forwardWalkQ (pos : Bool) {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycleOf pos L p) : let v : Fin 2 → ℚ := fun i => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ) (1 - matP (halvingPatternOf pos p L)).mulVec v = (signInt pos : ℚ) • transVecQ (halvingPatternOf pos p L) := by
  sorry

/-- Uniqueness of the cycle realizing a pattern `ks` whenever `D(ks) ≠ 0`. -/
theorem cycle_unique_of_denomD_ne_zero (pos : Bool) {L : ℕ} {p₁ p₂ : ℕ × ℕ} (h₁ : IsCycleOf pos L p₁) (h₂ : IsCycleOf pos L p₂) (hpat : halvingPatternOf pos p₁ L = halvingPatternOf pos p₂ L) (hD : denomD (halvingPatternOf pos p₁ L) ≠ 0) : p₁ = p₂ := by
  sorry

/-- Given `u : Fin 2 → ℤ` with odd entries, every backward state along a valid pattern has odd entries. -/
theorem backwardWalkZ_odd (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks) (u : Fin 2 → ℤ) (hu : ∀ i, u i % 2 = 1) : ∀ i, backwardWalkZ ks (signInt pos) u i % 2 = 1 := by
  sorry

theorem forwardWalk_matches_stepOf (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks) (u : Fin 2 → ℤ) (hu_odd : ∀ i, u i % 2 = 1) (hv_pos : ∀ i, 0 < backwardWalkZ ks (signInt pos) u i) : let v := backwardWalkZ ks (signInt pos) u let p : ℕ × ℕ := ((v 0).toNat, (v 1).toNat) IsOddPair p ∧ halvingPatternOf pos p ks.length = ks ∧ (stepOf pos)^[ks.length] p = ((u 0).toNat, (u 1).toNat) ∧ (∀ i, 0 < u i) := by
  sorry

/-- **Theorem 1(2) (Unimodular Cycle Criterion):** If `L ≥ 2` and `ks` is a valid, primitive, unimodular pattern of length `L`, then letting `pos := decide (Even L)` (so `T_{+1}` for even `L`, `T_{-1}` for odd `L`), there exists a UNIQUE pair `p : ℕ × ℕ` forming a primitive cycle of `stepOf pos` of length `L` with exact halving pattern `ks`. -/
theorem unimodular_criterion {ks : List ℕ} (hL : 2 ≤ ks.length) (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) : let pos : Bool := decide (Even ks.length) ∃! p : ℕ × ℕ, IsPrimitiveCycleOf pos ks.length p ∧ halvingPatternOf pos p ks.length = ks := by
  sorry

/-- Specialized Theorem 1(2) for even `L ≥ 2` (`T_{+1}`). -/
theorem unimodular_criterion_even {ks : List ℕ} (hL : 2 ≤ ks.length) (hev : Even ks.length) (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) : ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks := by
  sorry

/-- Specialized Theorem 1(2) for odd `L ≥ 3` (`T_{-1}`). -/
theorem unimodular_criterion_odd {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length) (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) : ∃! p : ℕ × ℕ, IsPrimitiveMirrorCycle ks.length p ∧ halvingPatternOf false p ks.length = ks := by
  sorry

/-- When `L ≥ 3` is odd and `ks` is unimodular, the unique rational solution for `T_{+1}` is strictly negative, so NO positive odd cycle of `T_{+1}` has halving pattern `ks`. -/
theorem unimodular_odd_no_pos_cycle {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length) (huni : IsUnimodular ks) {p : ℕ × ℕ} (hcyc : IsCycle ks.length p) : halvingPatternOf true p ks.length ≠ ks := by
  sorry

/-- The combinatorial sufficient form of Conjecture 6(1) implies Conjecture 6(1). -/
theorem combinatorial_implies_even_loops : C04CombinatorialConjecture → C04EvenLoopsConjecture := by
  sorry

/-- Conjecture 6(1) implies `T_{+1}` has infinitely many distinct primitive cycles. -/
theorem even_loops_implies_infinite_cycles : C04EvenLoopsConjecture → {p : ℕ × ℕ | ∃ L, IsPrimitiveCycle L p}.Infinite := by
  sorry

theorem v2_zero : v2 0 = 0 := by
  sorry

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by
  sorry

theorem v2_two_mul {m : ℕ} (hm : m ≠ 0) : v2 (2 * m) = 1 + v2 m := by
  sorry

theorem v2_two_pow_mul {k q : ℕ} (hq : q % 2 = 1) : v2 (2 ^ k * q) = k := by
  sorry

theorem two_pow_v2_dvd (m : ℕ) : 2 ^ v2 m ∣ m := by
  sorry

theorem two_pow_v2_mul_oddPart (m : ℕ) : 2 ^ v2 m * oddPart m = m := by
  sorry

theorem oddPart_mod_two {m : ℕ} (hm : m ≠ 0) : oddPart m % 2 = 1 := by
  sorry

theorem oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by
  sorry

theorem v2_and_oddPart_eq_of_mul_odd {m k q : ℕ} (heq : m = 2 ^ k * q) (hq : q % 2 = 1) : v2 m = k ∧ oddPart m = q := by
  sorry

theorem v2_pos_of_even {m : ℕ} (hm : m ≠ 0) (hev : m % 2 = 0) : 1 ≤ v2 m := by
  sorry

theorem stepNumOf_pos_and_even (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) : 2 ≤ stepNumOf pos p ∧ stepNumOf pos p % 2 = 0 := by
  sorry

theorem stepNumOf_cast_int (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) : (stepNumOf pos p : ℤ) = 2 * (p.2 : ℤ) + (p.1 : ℤ) + signInt pos := by
  sorry

theorem stepExpOf_pos (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) : 1 ≤ stepExpOf pos p := by
  sorry

theorem isOddPair_stepOf (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) : IsOddPair (stepOf pos p) := by
  sorry

theorem isOddPair_stepOf_iterate (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) : IsOddPair ((stepOf pos)^[n] p) := by
  sorry

theorem stepOf_eq_pair (pos : Bool) (p : ℕ × ℕ) : stepOf pos p = (p.2, oddPart (stepNumOf pos p)) := by
  sorry

theorem two_pow_stepExpOf_mul_next (pos : Bool) (p : ℕ × ℕ) : 2 ^ stepExpOf pos p * (stepOf pos p).2 = stepNumOf pos p := by
  sorry

theorem stepOf_and_exp_of_eq (pos : Bool) {p : ℕ × ℕ} {k q : ℕ} (heq : stepNumOf pos p = 2 ^ k * q) (hq : q % 2 = 1) : stepExpOf pos p = k ∧ stepOf pos p = (p.2, q) := by
  sorry

theorem halvingPatternOf_length (pos : Bool) (p : ℕ × ℕ) (L : ℕ) : (halvingPatternOf pos p L).length = L := by
  sorry

theorem halvingPatternOf_getElem (pos : Bool) (p : ℕ × ℕ) (L : ℕ) (j : ℕ) (hj : j < L) : (halvingPatternOf pos p L)[j]'(by simpa [halvingPatternOf_length] using hj) = stepExpOf pos ((stepOf pos)^[j] p) := by
  sorry

theorem matQ_nil : matQ [] = 1 := by
  sorry

theorem matQ_cons (k : ℕ) (ks : List ℕ) : matQ (k :: ks) = matQ ks * matN k := by
  sorry

theorem matQ_append (ks₁ ks₂ : List ℕ) : matQ (ks₁ ++ ks₂) = matQ ks₂ * matQ ks₁ := by
  sorry

theorem matQ_singleton (k : ℕ) : matQ [k] = matN k := by
  sorry

theorem matQ_concat (ks : List ℕ) (k : ℕ) : matQ (ks ++ [k]) = matN k * matQ ks := by
  sorry

/-- Determinant of `N_k` is `-2^k`. -/
theorem det_matN (k : ℕ) : (matN k).det = -((2 : ℤ) ^ k) := by
  sorry

/-- Determinant of `Q(k)` is `(-1)^L * 2^S`. -/
theorem det_matQ (ks : List ℕ) : (matQ ks).det = (-1 : ℤ) ^ ks.length * (2 : ℤ) ^ ks.sum := by
  sorry

theorem isUnimodular_iff_denomD (ks : List ℕ) : IsUnimodular ks ↔ denomD ks = (-1 : ℤ) ^ ks.length := by
  sorry

theorem halvingPatternOf_valid (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (L : ℕ) : IsValidPattern (halvingPatternOf pos p L) := by
  sorry

theorem lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) : lucas n = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  sorry

theorem two_mul_card_le_of_isIndepSetCycle {L : ℕ} (hL : 2 ≤ L) {I : Finset (Fin L)} (hI : IsIndepSetCycle L I) : 2 * I.card ≤ L := by
  sorry

/-- Exact 1-cycle classification for `T_{+1}`: only `(1, 1)` with pattern `[2]`. -/
theorem cycle_len_one_pos {p : ℕ × ℕ} (hcyc : IsCycle 1 p) : p = (1, 1) ∧ halvingPatternOf true p 1 = [2] := by
  sorry

/-- Exact 1-cycle classification for `T_{-1}`: only `(1, 1)` with pattern `[1]`. -/
theorem cycle_len_one_neg {p : ℕ × ℕ} (hcyc : IsMirrorCycle 1 p) : p = (1, 1) ∧ halvingPatternOf false p 1 = [1] := by
  sorry

/-- **Theorem 2(1) — Sign Law (unified for `T_{+1}` and `T_{-1}`):** For every cycle of `T_c` (`L ≥ 1`), `D(k) > 0` when `c = +1` and `D(k) < 0` when `c = -1`. -/
theorem sign_law (pos : Bool) {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycleOf pos L p) : if pos then 0 < denomD (halvingPatternOf pos p L) else denomD (halvingPatternOf pos p L) < 0 := by
  sorry

theorem sign_law_pos {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) : 0 < denomD (halvingPatternOf true p L) := by
  sorry

theorem sign_law_neg {L : ℕ} {p : ℕ × ℕ} (hcyc : IsMirrorCycle L p) : denomD (halvingPatternOf false p L) < 0 := by
  sorry

/-- **Theorem 2(1) — Jensen Floor:** Every cycle of `T_{+1}` of length `L ≥ 1` obeys `3 ^ L < 2 ^ S(k)`. -/
theorem two_pow_sum_gt_three_pow {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) : 3 ^ L < 2 ^ (halvingPatternOf true p L).sum := by
  sorry

/-- **Theorem 2(2) (Per-Length Finiteness for `T_{+1}`):** For every integer `L ≥ 1`, the map `T_{+1}` has only finitely many cycles of length `L`. -/
theorem finite_cycles_of_length (L : ℕ) (hL : 1 ≤ L) : {p : ℕ × ℕ | IsCycle L p}.Finite := by
  sorry

/-- Corollary: For every `L ≥ 1`, `T_{+1}` has only finitely many primitive cycles of length `L`. -/
theorem finite_primitive_cycles_of_length (L : ℕ) (hL : 1 ≤ L) : {p : ℕ × ℕ | IsPrimitiveCycle L p}.Finite := by
  sorry

/-- **Carry Lemma (Pure-`ℕ` Form):** If a nonempty list `l : List ℕ` of exponents satisfies `∑_{a ∈ l} 2^a = 2^M`, then `M ≤ a + l.length - 1` for every `a ∈ l`. -/
theorem carry_lemma_nat : ∀ (n : ℕ) (l : List ℕ) (M : ℕ), l.length = n → 1 ≤ n → (l.map (fun x => 2 ^ x)).sum = 2 ^ M → ∀ a ∈ l, M ≤ a + n - 1 := by
  sorry

/-- **Carry Lemma (Paper `ℤ`-Exponent Form):** If `N ≥ 1` integer exponents `e : Fin N → ℤ` satisfy `∑ r, (2 : ℚ) ^ (e r) = 1`, then `-(N - 1 : ℤ) ≤ e r` for every `r`. -/
theorem carry_lemma_int {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℤ) (hsum : ∑ r : Fin N, (2 : ℚ) ^ (e r) = 1) (r : Fin N) : -((N : ℤ) - 1) ≤ e r := by
  sorry

/-- **Theorem 2(3) (Explicit Unimodular Cap):** For every `L ≥ 2`, every unimodular pattern `ks` of length `L` satisfies `S(ks) ≤ L + lucas L - 1`. -/
theorem unimodular_sum_le {ks : List ℕ} (hL : 2 ≤ ks.length) (huni : IsUnimodular ks) : ks.sum ≤ ks.length + lucas ks.length - 1 := by
  sorry

/-- **Main Theorem 1(1) (Ring Independent-Set Trace Formula & Divisibility):** For every `L ≥ 2` and valid halving pattern `k : Fin L → ℕ`, `tr(Q(k)) = I_L(k)`, `|ℐ(C_L)| = lucas L`, and `2 ^ ((L + 1) / 2) ∣ I_L(k)`. -/
theorem main_thm1_trace_formula {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) (hk : ∀ j, 1 ≤ k j) : (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) ∧ (indepSetsCycle L).card = lucas L ∧ 2 ^ ((L + 1) / 2) ∣ indepSetSum L k := by
  sorry

/-- **Main Theorem 1(2) (Unimodular Cycle Criterion):** Every valid, primitive, unimodular pattern `ks` of length `L ≥ 2` determines a unique primitive cycle of `T_{+1}` (if `Even L`) or `T_{-1}` (if `Odd L`) with exact halving pattern `ks`. -/
theorem main_thm1_unimodular_criterion {ks : List ℕ} (hL : 2 ≤ ks.length) (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) : let pos : Bool := decide (Even ks.length) ∃! p : ℕ × ℕ, IsPrimitiveCycleOf pos ks.length p ∧ halvingPatternOf pos p ks.length = ks := by
  sorry

/-- **Main Theorem 2(1) (Sign Law and Jensen Floor):** Every `T_{+1}` cycle has `D(k) > 0` and `3^L < 2^S`; every `T_{-1}` cycle has `D(k) < 0`. -/
theorem main_thm2_sign_law_and_jensen : (∀ {L : ℕ} {p : ℕ × ℕ}, IsCycle L p → 0 < denomD (halvingPatternOf true p L) ∧ 3 ^ L < 2 ^ (halvingPatternOf true p L).sum) ∧ (∀ {L : ℕ} {p : ℕ × ℕ}, IsMirrorCycle L p → denomD (halvingPatternOf false p L) < 0) := by
  sorry

/-- **Main Theorem 2(2) (Per-Length Finiteness for `T_{+1}`):** For every `L ≥ 1`, `T_{+1}` has only finitely many cycles of length `L`. -/
theorem main_thm2_per_length_finiteness (L : ℕ) (hL : 1 ≤ L) : {p : ℕ × ℕ | IsCycle L p}.Finite := by
  sorry

/-- **Main Theorem 2(3) (Explicit Unimodular Sum Cap):** For every `L ≥ 2`, every unimodular pattern `ks` of length `L` satisfies `S(ks) ≤ L + lucas L - 1`. -/
theorem main_thm2_unimodular_sum_cap {ks : List ℕ} (hL : 2 ≤ ks.length) (huni : IsUnimodular ks) : ks.sum ≤ ks.length + lucas ks.length - 1 := by
  sorry

/-- **Main Proposition 3 (Mirror Contrast — Infinite 5-Cycle Family for `T_{-1}`):** `T_{-1}` admits an explicit infinite family of primitive non-unimodular 5-cycles (`D = -121`). -/
theorem main_prop3_mirror_five_cycles : {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite ∧ ∀ {K : ℕ}, 11 ≤ K → K % 10 = 1 → IsPrimitiveMirrorCycle 5 (2 * mirrorParam K - 1, 1) ∧ denomD [1, 1, 1, 1, K] = -121 := by
  sorry

/-- **Four Small Loops of `T_{+1}`:** Primitive cycles of lengths `1, 2, 54, 29` starting at `(1, 1)`, `(1, 3)`, `(109, 615)`, and `(2199, 6667)`. -/
theorem main_four_small_loops : IsPrimitiveCycle 1 (1, 1) ∧ IsPrimitiveCycle 2 (1, 3) ∧ IsPrimitiveCycle 54 (109, 615) ∧ IsPrimitiveCycle 29 (2199, 6667) := by
  sorry

/-- **Main Proposition 4 (Smallest Unimodular 12-Cycle & Complete Unimodular Census for Even `L ≤ 12`):** - `(768247, 3121313)` traces a primitive unimodular 12-cycle with `S = 20`, `322` independent sets summing to `2^20 = 1,048,576`, and distinct reversal twin `(1102001, 4297121)`. - Zero unimodular patterns exist at even `L ∈ {2, 4, 6, 8, 10}`. - Every unimodular 12-cycle of `T_{+1}` lies on the orbit of `(768247, 3121313)` or `(1102001, 4297121)`. -/
theorem main_prop4_witness_12_and_census_le_12 : IsPrimitiveCycle 12 (768247, 3121313) ∧ IsPrimitiveCycle 12 (1102001, 4297121) ∧ indepSetSum 12 k12Fn = 2 ^ 20 ∧ (∀ {L : ℕ}, Even L → 2 ≤ L → L ≤ 10 → ∀ {ks : List ℕ}, ks.length = L → IsValidPattern ks → ¬ IsUnimodular ks) ∧ (∀ {p : ℕ × ℕ}, IsCycle 12 p → IsUnimodular (halvingPatternOf true p 12) → (∃ r < 12, step^[r] p = (768247, 3121313)) ∨ (∃ r < 12, step^[r] p = (1102001, 4297121))) := by
  sorry

/-- **Main Proposition 5 (333 Archived Primitive Unimodular Cycles Through `L = 36`):** - All 333 archived entries in `loopsAll333` are verified primitive unimodular (`D = 1`) cycles of `T_{+1}` lying on pairwise disjoint orbits. - Every even length `L` with `12 ≤ L ≤ 36` admits a primitive unimodular `T_{+1}` cycle. - At `L = 36`, `(1,460,685,166,063,904,419, 2,328,020,849,736,368,435)` traces a primitive unimodular 36-cycle with `S = 59` and `D = 1`. -/
theorem main_prop5_all_333_even_cycles_through_36 : (loopsAll333.length = 333 ∧ (∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w) ∧ loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b))) ∧ (∀ {L : ℕ}, Even L → 12 ≤ L → L ≤ 36 → ∃ a b : ℕ, ∃ ks : List ℕ, ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧ halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1) ∧ IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) := by
  sorry

theorem eleven_dvd_two_pow_add_seven {K : ℕ} (hK : K % 10 = 1) : 11 ∣ 2 ^ (K + 1) + 7 := by
  sorry

theorem eleven_mul_mirrorParam {K : ℕ} (hK : K % 10 = 1) : 11 * mirrorParam K = 2 ^ (K + 1) + 7 := by
  sorry

theorem mirrorParam_mod_eight {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) : mirrorParam K % 8 = 5 := by
  sorry

theorem mirrorParam_ge_five {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) : 5 ≤ mirrorParam K := by
  sorry

/-- Exact transfer matrix `Q([1, 1, 1, 1, K]) = N_K N_1^4`. -/
theorem matQ_mirror_five (K : ℕ) : matQ [1, 1, 1, 1, K] = !![16 * (2 : ℤ) ^ K, 44 * (2 : ℤ) ^ K; 44, 120] := by
  sorry

/-- Trace of `Q([1, 1, 1, 1, K])` is `2^(K + 4) + 120`. -/
theorem trace_matQ_mirror_five (K : ℕ) : (matQ [1, 1, 1, 1, K]).trace = (2 : ℤ) ^ (K + 4) + 120 := by
  sorry

/-- Denominator `D([1, 1, 1, 1, K]) = -121` for every `K`. -/
theorem denomD_mirror_five (K : ℕ) : denomD [1, 1, 1, 1, K] = -121 := by
  sorry

/-- **Proposition 3 (Mirror 5-Cycle Family):** For every `K ≥ 11` with `K % 10 = 1`, setting `x = mirrorParam K = (2^(K + 1) + 7) / 11`, the pair `(2 * x - 1, 1)` starts a primitive 5-cycle of the mirror map `T_{-1}` with states `(2*x - 1, 1, x, x, (3*x - 1)/2)`, exact halving pattern `[1, 1, 1, 1, K]`, and denominator `D = -121`. -/
theorem mirror_five_cycle {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) : let x := mirrorParam K let p0 : ℕ × ℕ := (2 * x - 1, 1) x % 8 = 5 ∧ IsPrimitiveMirrorCycle 5 p0 ∧ halvingPatternOf false p0 5 = [1, 1, 1, 1, K] ∧ denomD [1, 1, 1, 1, K] = -121 ∧ mirrorStep p0 = (1, x) ∧ mirrorStep^[2] p0 = (x, x) ∧ mirrorStep^[3] p0 = (x, (3 * x - 1) / 2) ∧ mirrorStep^[4] p0 = ((3 * x - 1) / 2, 2 * x - 1) ∧ mirrorStep^[5] p0 = p0 := by
  sorry

/-- Corollary of Proposition 3: The mirror map `T_{-1}` has infinitely many distinct primitive 5-cycles. -/
theorem mirror_infinite_five_cycles : {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by
  sorry

theorem sanity_oddPart_24 : oddPart 24 = 3 := by
  sorry

theorem sanity_step_3_5 : step (3, 5) = (5, 7) := by
  sorry

theorem sanity_lucas_12 : lucas 12 = 322 := by
  sorry

theorem sanity_denomD_k12 : denomD k12 = 1 := by
  sorry

/-- When `L ≥ 3` is odd and `ks` is unimodular, any rational fixed point `v` of the `T_{+1}` forward affine walk `forwardWalkQ ks 1` is strictly negative in both coordinates (`v 0 < 0` and `v 1 < 0`). -/
theorem unimodular_odd_neg_rat_fixed_point {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length) (huni : IsUnimodular ks) {v : Fin 2 → ℚ} (hfix : forwardWalkQ ks 1 v = v) : v 0 < 0 ∧ v 1 < 0 := by
  sorry

/-- **Paper Theorem 1 (Ring Independent-Set Trace Formula and Unimodular Cycle Criterion):** Exact 1-to-1 bundle matching Theorem 1(1)--(2) of Draft 3: 1. `tr(Q) = I_L(k)`, `|ℐ(C_L)| = lucas L`, `2^⌈L/2⌉ ∣ tr(Q)`, `D(k) ≡ (-1)^L (mod 2^⌈L/2⌉)`, and cyclic-shift and reversal invariance of `I_L(k)` and `tr(Q)`. 2. Every valid primitive unimodular `ks` of length `L ≥ 2` is the exact halving pattern of a unique positive odd primitive cycle of `T_{+1}` if `Even L`, or of `T_{-1}` if `Odd L` (with strictly negative `T_{+1}` rational fixed point and no positive `T_{+1}` cycle). -/
theorem paper_thm1_criterion : (∀ {L : ℕ}, 2 ≤ L → ∀ (k : Fin L → ℕ), (∀ j, 1 ≤ k j) → (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) ∧ (indepSetsCycle L).card = lucas L ∧ 2 ^ ((L + 1) / 2) ∣ indepSetSum L k ∧ indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k) ∧ (∀ {ks : List ℕ}, 2 ≤ ks.length → IsValidPattern ks → (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace ∧ (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length ∧ (∀ r : ℕ, (matQ (ks.rotate r)).trace = (matQ ks).trace) ∧ (matQ ks.reverse).trace = (matQ ks).trace) ∧ (∀ {ks : List ℕ}, 2 ≤ ks.length → IsValidPattern ks → IsPrimitivePattern ks → IsUnimodular ks → (Even ks.length → ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks) ∧ (Odd ks.length → (∃! p : ℕ × ℕ, IsPrimitiveMirrorCycle ks.length p ∧ halvingPatternOf false p ks.length = ks) ∧ (∀ {v : Fin 2 → ℚ}, forwardWalkQ ks 1 v = v → v 0 < 0 ∧ v 1 < 0) ∧ (∀ {p : ℕ × ℕ}, IsCycle ks.length p → halvingPatternOf true p ks.length ≠ ks))) := by
  sorry

/-- **Paper Theorem 2 (Sign Law, Per-Length Finiteness, and Unimodular Exponent Bound):** Exact 1-to-1 bundle matching Theorem 2(1)--(3) of Draft 3. -/
theorem paper_thm2_finiteness : (∀ {L : ℕ} {p : ℕ × ℕ}, IsCycle L p → 0 < denomD (halvingPatternOf true p L) ∧ 3 ^ L < 2 ^ (halvingPatternOf true p L).sum) ∧ (∀ {L : ℕ} {p : ℕ × ℕ}, IsMirrorCycle L p → denomD (halvingPatternOf false p L) < 0) ∧ (∀ L : ℕ, 1 ≤ L → {p : ℕ × ℕ | IsCycle L p}.Finite) ∧ (∀ {ks : List ℕ}, 2 ≤ ks.length → IsUnimodular ks → ks.sum ≤ ks.length + lucas ks.length - 1) := by
  sorry

/-- **Paper Proposition 3 (Failure of Per-Length Finiteness for the Mirror Map):** Exact 1-to-1 bundle matching Proposition 3 of Draft 3. -/
theorem paper_prop3_mirror_contrast : (∀ {K : ℕ}, 11 ≤ K → K % 10 = 1 → let x := mirrorParam K let p0 : ℕ × ℕ := (2 * x - 1, 1) 11 ∣ 2 ^ (K + 1) + 7 ∧ 11 * x = 2 ^ (K + 1) + 7 ∧ x % 8 = 5 ∧ IsPrimitiveMirrorCycle 5 p0 ∧ halvingPatternOf false p0 5 = [1, 1, 1, 1, K] ∧ denomD [1, 1, 1, 1, K] = -121 ∧ mirrorStep p0 = (1, x) ∧ mirrorStep^[2] p0 = (x, x) ∧ mirrorStep^[3] p0 = (x, (3 * x - 1) / 2) ∧ mirrorStep^[4] p0 = ((3 * x - 1) / 2, 2 * x - 1) ∧ mirrorStep^[5] p0 = p0) ∧ {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by
  sorry

/-- **Paper Proposition 4 (Smallest Unimodular 12-Cycle and Complete Unimodular Census for Even `L ≤ 12`):** Exact 1-to-1 bundle matching Proposition 4 of Draft 3: - `(768247, 3121313)` primitive 12-cycle with pattern `k12`, `S = 20`, `L_12 = 322` independent sets summing to `2^20 = 1,048,576`, `D = 1`, least term `768247`. - Exact Theorem 2(3) caps `L + L_L - 1 = 4, 10, 23, 54, 132, 333` for `L = 2, 4, 6, 8, 10, 12`. - Complete valid unimodular pattern exclusion (`k ∈ ℤ_{≥ 1}^L`) at even `L ∈ {2, 4, 6, 8, 10}`. - Distinct reversal twin `(1102001, 4297121)` with pattern `k12Rev` and minimum term `1102001`. - Complete 2-orbit classification of all unimodular 12-cycles of `T_{+1}`. -/
theorem paper_prop4_witness_12_and_census_le_12 : (IsPrimitiveCycle 12 (768247, 3121313) ∧ halvingPatternOf true (768247, 3121313) 12 = k12 ∧ k12.sum = 20 ∧ (matQ k12).trace = 1048576 ∧ IsUnimodular k12 ∧ denomD k12 = 1 ∧ (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1)) ∧ ((indepSetsCycle 12).card = 322 ∧ lucas 12 = 322 ∧ indepSetSum 12 k12Fn = 2 ^ 20) ∧ (2 + lucas 2 - 1 = 4 ∧ 4 + lucas 4 - 1 = 10 ∧ 6 + lucas 6 - 1 = 23 ∧ 8 + lucas 8 - 1 = 54 ∧ 10 + lucas 10 - 1 = 132 ∧ 12 + lucas 12 - 1 = 333) ∧ (∀ {L : ℕ}, Even L → 2 ≤ L → L ≤ 10 → ∀ {ks : List ℕ}, ks.length = L → IsValidPattern ks → ¬ IsUnimodular ks) ∧ (IsPrimitiveCycle 12 (1102001, 4297121) ∧ halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧ k12Rev.sum = 20 ∧ IsUnimodular k12Rev ∧ denomD k12Rev = 1 ∧ IsCyclicShift k12.reverse k12Rev ∧ ¬ IsCyclicShift k12 k12Rev ∧ (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) ∧ ¬ SameOrbit (768247, 3121313) (1102001, 4297121)) ∧ (∀ {p : ℕ × ℕ}, IsCycle 12 p → IsUnimodular (halvingPatternOf true p 12) → (∃ r < 12, step^[r] p = (768247, 3121313)) ∨ (∃ r < 12, step^[r] p = (1102001, 4297121))) := by
  sorry

/-- **Paper Proposition 5 (333 Verified Pairwise Disjoint Even-Length Unimodular Cycles Through `L = 36`):** Exact 1-to-1 bundle matching Proposition 5 of Draft 3: - All 333 entries in `loopsAll333` are verified primitive unimodular (`D = 1`) cycles of `T_{+1}` on pairwise disjoint orbits with `3^L < 2^S` and exact minimum element `w.a`. - Existence of a primitive unimodular (`D = 1`) cycle of `T_{+1}` at every even `12 ≤ L ≤ 36`. - Exact per-length verified lower-bound counts `[2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]`, exact per-length head witnesses, AND attained per-length minima over the archived witnesses (`w.len = L ∧ min_L ≤ w.a`) across every archived cycle at `L = 12, 14, ..., 36`. - Headline `L = 36` witness `(1460685166063904419, 2328020849736368435)` with `k36`, `S = 59`, `D = 1`, `3^36 < 2^59`, and least term `1,460,685,166,063,904,419`. - Reversal-pair closure across all 308 verified loops at `L ∈ {12, 14, 16, 18, 20, 22}`. -/
theorem paper_prop5_census_36 : (loopsAll333.length = 333 ∧ (∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w) ∧ loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b))) ∧ (∀ {L : ℕ}, Even L → 12 ≤ L → L ≤ 36 → ∃ a b : ℕ, ∃ ks : List ℕ, ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧ halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1) ∧ (([loops12.length, loops14.length, loops16.length, loops18.length, loops20.length, loops22.length, loops24.length, loops26.length, loops28.length, loops30.length, loops32.length, loops34.length, loops36.length] = [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]) ∧ ([loops12.head?.map (·.a), loops14.head?.map (·.a), loops16.head?.map (·.a), loops18.head?.map (·.a), loops20.head?.map (·.a), loops22.head?.map (·.a), loops24.head?.map (·.a), loops26.head?.map (·.a), loops28.head?.map (·.a), loops30.head?.map (·.a), loops32.head?.map (·.a), loops34.head?.map (·.a), loops36.head?.map (·.a)] = [some 768247, some 7051559, some 73102551, some 729551789, some 7177273775, some 62398364703, some 918725920319, some 10991570958047, some 148176299432591, some 2042530046742771, some 8934629109185893, some 57655742904218627, some 1460685166063904419]) ∧ ((∀ w ∈ loops12, w.len = 12 ∧ 768247 ≤ w.a) ∧ (∀ w ∈ loops14, w.len = 14 ∧ 7051559 ≤ w.a) ∧ (∀ w ∈ loops16, w.len = 16 ∧ 73102551 ≤ w.a) ∧ (∀ w ∈ loops18, w.len = 18 ∧ 729551789 ≤ w.a) ∧ (∀ w ∈ loops20, w.len = 20 ∧ 7177273775 ≤ w.a) ∧ (∀ w ∈ loops22, w.len = 22 ∧ 62398364703 ≤ w.a) ∧ (∀ w ∈ loops24, w.len = 24 ∧ 918725920319 ≤ w.a) ∧ (∀ w ∈ loops26, w.len = 26 ∧ 10991570958047 ≤ w.a) ∧ (∀ w ∈ loops28, w.len = 28 ∧ 148176299432591 ≤ w.a) ∧ (∀ w ∈ loops30, w.len = 30 ∧ 2042530046742771 ≤ w.a) ∧ (∀ w ∈ loops32, w.len = 32 ∧ 8934629109185893 ≤ w.a) ∧ (∀ w ∈ loops34, w.len = 34 ∧ 57655742904218627 ≤ w.a) ∧ (∀ w ∈ loops36, w.len = 36 ∧ 1460685166063904419 ≤ w.a))) ∧ (IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧ halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧ k36.sum = 59 ∧ IsUnimodular k36 ∧ denomD k36 = 1 ∧ 3 ^ 36 < 2 ^ 59 ∧ (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1)) ∧ ((loops12.length + loops14.length + loops16.length + loops18.length + loops20.length + loops22.length = 308) ∧ (∀ w ∈ loops12, ∃ u ∈ loops12, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops14, ∃ u ∈ loops14, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops16, ∃ u ∈ loops16, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops18, ∃ u ∈ loops18, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops20, ∃ u ∈ loops20, IsCyclicShift w.ks.reverse u.ks) ∧ (∀ w ∈ loops22, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks)) := by
  sorry

/-- Monotonicity of `I_L(k) / 2^S` in pure `ℕ`: if `k₁ ≤ k₂` coordinatewise, then `I_L(k₂) * 2^{S₁} ≤ I_L(k₁) * 2^{S₂}`. -/
theorem indepSetSum_mono {L : ℕ} (_hL : 2 ≤ L) {k₁ k₂ : Fin L → ℕ} (hle : ∀ j, k₁ j ≤ k₂ j) : indepSetSum L k₂ * 2 ^ (∑ j : Fin L, k₁ j) ≤ indepSetSum L k₁ * 2 ^ (∑ j : Fin L, k₂ j) := by
  sorry

/-- Pruning inequality: if `ks₁ ≤ ks₂` coordinatewise (same length `≥ 2`) and `ks₂` is unimodular, then `2 ^ ks₁.sum ≤ traceNat ks₁`. -/
theorem unimodular_trace_lower_bound {ks₁ ks₂ : List ℕ} (hL : 2 ≤ ks₁.length) (hlen : ks₁.length = ks₂.length) (hle : ∀ i (hi : i < ks₁.length), ks₁[i] ≤ ks₂[i]'(hlen ▸ hi)) (huni : IsUnimodular ks₂) : 2 ^ ks₁.sum ≤ traceNat ks₁ := by
  sorry

/-- Every nonempty list has a cyclic shift whose last element is maximal among all entries. -/
theorem exists_rotate_last_max {ks : List ℕ} (hne : ks ≠ []) : ∃ r < ks.length, ∃ pre : List ℕ, ∃ kLast : ℕ, ks.rotate r = pre ++ [kLast] ∧ ∀ x ∈ pre, x ≤ kLast := by
  sorry

theorem matPowN1_eq_matProdNat (r : ℕ) : matPowN1 r = matProdNat (List.replicate r 1) := by
  sorry

theorem matProdNat_append (l₁ l₂ : List ℕ) : matProdNat (l₁ ++ l₂) = matMulNat (matProdNat l₂) (matProdNat l₁) := by
  sorry

theorem matProdNat_concat (l : List ℕ) (k : ℕ) : matProdNat (l ++ [k]) = matMulNkNat k (matProdNat l) := by
  sorry

theorem v2Fuel_two_pow : ∀ (fuel k : ℕ), k ≤ fuel → v2Fuel fuel (2 ^ k) = k := by
  sorry

theorem pow2Safe_eq (e : ℕ) : pow2Safe e = 2 ^ e := by
  sorry

theorem checkLastUnimodular_sound {revPre : List ℕ} {q : Mat2Nat} {s curMax smax kLast : ℕ} {allowed : List (List ℕ)} (hq : q = matProdNat revPre.reverse) (hs : s = revPre.sum) (hk1 : 1 ≤ kLast) (hmax : curMax ≤ kLast) (hcap : s + kLast ≤ smax) (huni : IsUnimodular (revPre.reverse ++ [kLast])) (hchk : checkLastUnimodular revPre q s curMax smax allowed = true) : (revPre.reverse ++ [kLast]) ∈ allowed := by
  sorry

/-- Soundness of `dfsCheck` for any remaining depth `left ≥ 1`. -/
theorem dfsCheck_sound : ∀ (left : ℕ) (revPre : List ℕ) (q : Mat2Nat) (s curMax smax : ℕ) (allowed : List (List ℕ)), 1 ≤ left → q = matProdNat revPre.reverse → s = revPre.sum → dfsCheck left revPre q s curMax smax allowed = true → ∀ (suf : List ℕ), suf.length = left → IsValidPattern suf → (∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne) → s + suf.sum ≤ smax → 2 ≤ revPre.length + left → IsUnimodular (revPre.reverse ++ suf) → (revPre.reverse ++ suf) ∈ allowed := by
  sorry

/-- Top-level reduction: if `dfsCheck L [] ⟨1,0,0,1⟩ 0 1 (L + lucas L - 1) allowed = true` for `L ≥ 2`, then EVERY valid unimodular pattern of length `L` is a cyclic shift of some pattern in `allowed`! -/
theorem unimodular_classification_of_dfs {L : ℕ} (hL : 2 ≤ L) {allowed : List (List ℕ)} (hchk : dfsCheck L [] ⟨1, 0, 0, 1⟩ 0 1 (L + lucas L - 1) allowed = true) {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) (huni : IsUnimodular ks) : ∃ a ∈ allowed, IsCyclicShift ks a := by
  sorry

theorem no_unimodular_L2 {ks : List ℕ} (hlen : ks.length = 2) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

theorem no_unimodular_L4 {ks : List ℕ} (hlen : ks.length = 4) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

theorem no_unimodular_L6 {ks : List ℕ} (hlen : ks.length = 6) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

theorem no_unimodular_L8 {ks : List ℕ} (hlen : ks.length = 8) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

theorem no_unimodular_L10 {ks : List ℕ} (hlen : ks.length = 10) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

/-- **Proposition 4 (Complete Exclusion for Even `L ≤ 10`):** There are ZERO unimodular patterns (and hence zero unimodular cycles of `T_{+1}`) at every even length `L ∈ {2, 4, 6, 8, 10}`. -/
theorem no_unimodular_even_le_10 {L : ℕ} (hev : Even L) (hL2 : 2 ≤ L) (hL10 : L ≤ 10) {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) : ¬ IsUnimodular ks := by
  sorry

/-- **Proposition 4 (Complete Unimodular Classification at `L = 12`):** Every valid unimodular pattern `ks` of length `12` (unconditionally, with no cap assumption) is a cyclic shift of either `k12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]` or its reversal twin `k12Rev = [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1]`. -/
theorem unimodular_L12_classification {ks : List ℕ} (hlen : ks.length = 12) (hval : IsValidPattern ks) (huni : IsUnimodular ks) : IsCyclicShift ks k12 ∨ IsCyclicShift ks k12Rev := by
  sorry

/-- **Proposition 4 (Exact 2-Orbit Unimodular Theorem at `L = 12`):** Every cycle `p` of `T_{+1}` of length `12` with unimodular halving pattern lies on the orbit of either `(768247, 3121313)` or its reversal twin `(1102001, 4297121)`. -/
theorem unimodular_cycles_L12_exact {p : ℕ × ℕ} (hcyc : IsCycle 12 p) (huni : IsUnimodular (halvingPatternOf true p 12)) : (∃ r < 12, step^[r] p = (768247, 3121313)) ∨ (∃ r < 12, step^[r] p = (1102001, 4297121)) := by
  sorry

theorem matMulNkNat_toMatrix (k : ℕ) (q : Mat2Nat) : (matMulNkNat k q).toMatrix = matN k * q.toMatrix := by
  sorry

theorem matMulNat_toMatrix (m₁ m₂ : Mat2Nat) : (matMulNat m₁ m₂).toMatrix = m₁.toMatrix * m₂.toMatrix := by
  sorry

theorem matProdNatAux_toMatrix (ks : List ℕ) (acc : Mat2Nat) : (matProdNatAux acc ks).toMatrix = matQ ks * acc.toMatrix := by
  sorry

theorem matProdNat_toMatrix (ks : List ℕ) : (matProdNat ks).toMatrix = matQ ks := by
  sorry

theorem traceNat_eq (ks : List ℕ) : (traceNat ks : ℤ) = (matQ ks).trace := by
  sorry

theorem denomDNat_eq (ks : List ℕ) : denomDNat ks = denomD ks := by
  sorry

theorem isUnimodularBool_iff (ks : List ℕ) : isUnimodularBool ks = true ↔ IsUnimodular ks := by
  sorry

theorem isPrimitiveBool_iff (ks : List ℕ) : isPrimitiveBool ks = true ↔ IsPrimitivePattern ks := by
  sorry

/-- If a cycle's halving pattern is primitive, then the cycle itself is primitive. -/
theorem isPrimitiveCycle_of_primitive_pattern (pos : Bool) {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycleOf pos L p) (hprim : IsPrimitivePattern (halvingPatternOf pos p L)) : IsPrimitiveCycleOf pos L p := by
  sorry

theorem checkStepsMinAux_sound (pos : Bool) (minVal : ℕ) : ∀ (ks : List ℕ) (a b a' b' : ℕ), checkStepsMinAux pos minVal a b ks = some (a', b') → (stepOf pos)^[ks.length] (a, b) = (a', b') ∧ halvingPatternOf pos (a, b) ks.length = ks ∧ (∀ j < ks.length, minVal ≤ ((stepOf pos)^[j] (a, b)).1) := by
  sorry

theorem checkCycleWithMinBool_sound {pos : Bool} {minVal a b : ℕ} {ks : List ℕ} (h : checkCycleWithMinBool pos minVal a b ks = true) : IsPrimitiveCycleOf pos ks.length (a, b) ∧ halvingPatternOf pos (a, b) ks.length = ks ∧ (∀ j < ks.length, minVal ≤ ((stepOf pos)^[j] (a, b)).1) := by
  sorry

theorem oddPartFuel_sound : ∀ (fuel m : ℕ), m ≠ 0 → oddPartFuel fuel m % 2 = 1 → oddPartFuel fuel m = oddPart m := by
  sorry

theorem walkFast_sound : ∀ (n : ℕ) (p p' : ℕ × ℕ), walkFast n p = some p' → step^[n] p = p' := by
  sorry

/-- Small loop 1: `(1, 1)` is a primitive 1-cycle (`S = 2, D = 1`). -/
theorem small_loop_1 : IsPrimitiveCycle 1 (1, 1) ∧ halvingPatternOf true (1, 1) 1 = [2] ∧ ([2] : List ℕ).sum = 2 ∧ denomD [2] = 1 := by
  sorry

/-- Small loop 2: `(1, 3)` is a primitive 2-cycle (`S = 4, D = 3`). -/
theorem small_loop_2 : IsPrimitiveCycle 2 (1, 3) ∧ halvingPatternOf true (1, 3) 2 = [3, 1] ∧ ([3, 1] : List ℕ).sum = 4 ∧ denomD [3, 1] = 3 := by
  sorry

/-- Small loop 3: `(109, 615)` is a primitive 54-cycle (`S = 91`, `D = 16,638,719,030,521,076,910,129,153`, minimum element `109`). -/
theorem small_loop_54 : IsPrimitiveCycle 54 (109, 615) ∧ halvingPatternOf true (109, 615) 54 = kSmall54 ∧ kSmall54.sum = 91 ∧ denomD kSmall54 = 16638719030521076910129153 ∧ (∀ j < 54, 109 ≤ (step^[j] (109, 615)).1) := by
  sorry

/-- Small loop 4: `(2199, 6667)` is a primitive 29-cycle (`S = 48`, `D = 245,020,229,631`, minimum element `2199`). -/
theorem small_loop_29 : IsPrimitiveCycle 29 (2199, 6667) ∧ halvingPatternOf true (2199, 6667) 29 = kSmall29 ∧ kSmall29.sum = 48 ∧ denomD kSmall29 = 245020229631 ∧ (∀ j < 29, 2199 ≤ (step^[j] (2199, 6667)).1) := by
  sorry

/-- Worked example `(3, 5)`: exact 8-step walk enters the 2-cycle `(1, 3)` at step 5. -/
theorem worked_example_3_5 : step^[5] (3, 5) = (3, 1) ∧ step^[6] (3, 5) = (1, 3) ∧ step^[8] (3, 5) = (1, 3) ∧ halvingPatternOf true (3, 5) 8 = [1, 2, 1, 3, 4, 1, 3, 1] := by
  sorry

/-- Exact rational fixed-point checks for length-2 patterns `(1, 4)` and `(1, 2)`. -/
theorem length2_rational_examples : forwardWalkQ [1, 4] 1 ![17 / 11, 3 / 11] = ![17 / 11, 3 / 11] ∧ forwardWalkQ [1, 2] 1 ![-5, -3] = ![-5, -3] := by
  sorry

/-- **Proposition 4 (Smallest Unimodular 12-Cycle Witness):** `(768247, 3121313)` traces a primitive 12-cycle of `T_{+1}` with exact halving pattern `k12`, `S = 20`, `tr(Q) = 2^20 = 1,048,576`, `D = 1`, and least term `768247`. -/
theorem smallest_12_cycle : IsPrimitiveCycle 12 (768247, 3121313) ∧ halvingPatternOf true (768247, 3121313) 12 = k12 ∧ k12.sum = 20 ∧ (matQ k12).trace = 1048576 ∧ IsUnimodular k12 ∧ denomD k12 = 1 ∧ (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1) := by
  sorry

/-- Full 12-step state table check for the smallest unimodular 12-cycle (`terms12`). -/
theorem smallest_12_cycle_table : ∀ j : Fin 12, (step^[j.val] (768247, 3121313)).1 = terms12[j.val] := by
  sorry

/-- Exact linear closure equations from Section 2 for `(a, b) = (768247, 3121313)`. -/
theorem smallest_12_cycle_linear_closure : forwardWalkQ k12 1 ![768247, 3121313] = ![768247, 3121313] ∧ (44800 * (768247 : ℤ) + 118016 * 3121313 + 342528 = 2 ^ 19 * 768247) ∧ (364032 * (768247 : ℤ) + 958976 * 3121313 + 3152896 = 2 ^ 20 * 3121313) := by
  sorry

/-- Reversal twin of `k12`: `(1102001, 4297121)` is a distinct primitive unimodular 12-cycle. -/
theorem reversal_twin_12_cycle : IsPrimitiveCycle 12 (1102001, 4297121) ∧ halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧ k12Rev.sum = 20 ∧ IsUnimodular k12Rev ∧ denomD k12Rev = 1 ∧ IsCyclicShift k12.reverse k12Rev ∧ ¬ IsCyclicShift k12 k12Rev ∧ (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) := by
  sorry

/-- **Proposition 4 (322-Term Ring Independent-Set Sum):** `|ℐ(C_12)| = lucas 12 = 322`, `I_12(k12) = 2^20 = 1,048,576`, and the exact exponent histogram across the 322 independent sets is `6·2^8 + 47·2^9 + 97·2^10 + 71·2^11 + 42·2^12 + 44·2^13 + 15·2^14 = 2^20`. -/
theorem indepSet_12_exact : (indepSetsCycle 12).card = 322 ∧ lucas 12 = 322 ∧ indepSetSum 12 k12Fn = 2 ^ 20 ∧ indepHist12 = ⟨322, 6, 47, 97, 71, 42, 44, 15, 2 ^ 20⟩ ∧ 6 * 2 ^ 8 + 47 * 2 ^ 9 + 97 * 2 ^ 10 + 71 * 2 ^ 11 + 42 * 2 ^ 12 + 44 * 2 ^ 13 + 15 * 2 ^ 14 = 2 ^ 20 := by
  sorry

/-- All 12 `+1` single-coordinate mutations and all 6 `-1` mutations (where `k_j > 1`) of `k12` destroy `D = 1` (18 of 18 mutations break unimodularity). -/
theorem k12_exponent_mutations_break_D1 : (∀ i : Fin 12, denomD (k12.set i.val (k12[i.val] + 1)) ≠ 1) ∧ (∀ i : Fin 12, 1 < k12[i.val] → denomD (k12.set i.val (k12[i.val] - 1)) ≠ 1) ∧ ((List.finRange 12).countP (fun i => 1 < k12[i.val]) = 6) := by
  sorry

/-- All 4 odd-neighbor perturbations `(768247 ± 2, 3121313)` and `(768247, 3121313 ± 2)` collapse to the small loops `(1, 1)` or `(1, 3)` within 225 steps (specifically `(768245, 3121313)` reaches `(1, 1)` in 63 steps). -/
theorem k12_neighbor_perturbations_collapse : step^[63] (768245, 3121313) = (1, 1) ∧ step^[225] (768249, 3121313) = (1, 3) ∧ step^[165] (768247, 3121311) = (1, 3) ∧ step^[151] (768247, 3121315) = (1, 1) := by
  sorry

end C04EvenLoops
