/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Defs
public import C04EvenLoops.Criterion
public import C04EvenLoops.Finiteness
public import C04EvenLoops.MirrorContrast
public import C04EvenLoops.Witness12AndSmall
public import C04EvenLoops.UnimodularCensus12
public import C04EvenLoops.Census36Data
public import C04EvenLoops.Census36
public import C04EvenLoops.Main

import Mathlib.Tactic

/-!
# Draft 3 Headline Theorem Bundles for `C04EvenLoops`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning Draft 3 Theorems 1--2 and
Propositions 3--5 with the `C04EvenLoops` library (`182` core public theorems + `11`
Draft 3 alignment and sanity theorems = `193` audited public theorems and lemmas, `0 sorry`,
`0 native_decide`, standard 3 axioms only). All upstream library modules (`Defs`, `Criterion`,
`Finiteness`, `MirrorContrast`, `Witness12AndSmall`, `UnimodularCensus12`, `Census36Data`,
`Census36`, `Main`) remain untouched.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### Sanity Witnesses for Trust Boundary Audit -/

theorem sanity_oddPart_24 : oddPart 24 = 3 := by
  have h : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  exact (v2_and_oddPart_eq_of_mul_odd h (by decide)).2

theorem sanity_step_3_5 : step (3, 5) = (5, 7) := by
  have h : walkFast 1 (3, 5) = some (5, 7) := by decide
  simpa using walkFast_sound 1 (3, 5) (5, 7) h

theorem sanity_lucas_12 : lucas 12 = 322 := rfl

theorem sanity_denomD_k12 : denomD k12 = 1 :=
  smallest_12_cycle.2.2.2.2.2.1

/-! ### Helper: Strict Negativity of the Odd-Length Unimodular `T_{+1}` Rational Fixed Point -/

/-- When `L ≥ 3` is odd and `ks` is unimodular, any rational fixed point `v` of the `T_{+1}`
forward affine walk `forwardWalkQ ks 1` is strictly negative in both coordinates (`v 0 < 0`
and `v 1 < 0`). -/
theorem unimodular_odd_neg_rat_fixed_point {ks : List ℕ} (hL : 3 ≤ ks.length)
    (hodd : Odd ks.length) (huni : IsUnimodular ks) {v : Fin 2 → ℚ}
    (hfix : forwardWalkQ ks 1 v = v) :
    v 0 < 0 ∧ v 1 < 0 := by
  rw [forwardWalkQ_eq_affine] at hfix
  simp only [one_smul] at hfix
  have hlin : (1 - matP ks).mulVec v = transVecQ ks := by
    ext i
    have hi := congrFun hfix i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  let invM : Matrix (Fin 2) (Fin 2) ℚ := ((-1 : ℚ) ^ ks.length) • matQQ ks
  have hinv_left : invM * (1 - matP ks) = 1 := by
    have hcomm : invM * (1 - matP ks) = (1 - matP ks) * invM := by
      have hQ : matQQ ks * matP ks = matP ks * matQQ ks := by simp [matP]
      simp only [invM, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
        Matrix.mul_one, Matrix.one_mul, hQ]
    rw [hcomm]
    exact one_sub_matP_mul_cayley_inv huni
  have hmul := congrArg (fun u => invM.mulVec u) hlin
  rw [Matrix.mulVec_mulVec, hinv_left, Matrix.one_mulVec] at hmul
  have hneg : ∀ i : Fin 2, v i = -((matQQ ks).mulVec (transVecQ ks) i) := fun i => by
    have hi := congrFun hmul i
    simpa only [invM, Odd.neg_one_pow hodd, neg_smul, one_smul, Matrix.neg_mulVec,
      Pi.neg_apply] using hi
  have hpos : ∀ i : Fin 2, 0 < (matQQ ks).mulVec (transVecQ ks) i := fun i => by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := matQQ_pos (by omega : 2 ≤ ks.length) i 0
    have h1 := matQQ_pos (by omega : 2 ≤ ks.length) i 1
    have ht0 := transVecQ_pos (by omega : 2 ≤ ks.length) 0
    have ht1 := transVecQ_pos (by omega : 2 ≤ ks.length) 1
    positivity
  exact ⟨by linarith [hneg 0, hpos 0], by linarith [hneg 1, hpos 1]⟩

/-! ### Paper Draft 3 1-to-1 Headline Theorem & Proposition Bundles -/

/-- **Paper Theorem 1 (Ring Independent-Set Trace Formula and Unimodular Cycle Criterion):**
Exact 1-to-1 bundle matching Theorem 1(1)--(2) of Draft 3:
1. `tr(Q) = I_L(k)`, `|ℐ(C_L)| = lucas L`, `2^⌈L/2⌉ ∣ tr(Q)`, `D(k) ≡ (-1)^L (mod 2^⌈L/2⌉)`,
   and cyclic-shift and reversal invariance of `I_L(k)` and `tr(Q)`.
2. Every valid primitive unimodular `ks` of length `L ≥ 2` is the exact halving pattern of
   a unique positive odd primitive cycle of `T_{+1}` if `Even L`, or of `T_{-1}` if `Odd L`
   (with strictly negative `T_{+1}` rational fixed point and no positive `T_{+1}` cycle). -/
theorem paper_thm1_criterion :
    (∀ {L : ℕ}, 2 ≤ L → ∀ (k : Fin L → ℕ), (∀ j, 1 ≤ k j) →
      (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) ∧
        (indepSetsCycle L).card = lucas L ∧
        2 ^ ((L + 1) / 2) ∣ indepSetSum L k ∧
        indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k) ∧
    (∀ {ks : List ℕ}, 2 ≤ ks.length → IsValidPattern ks →
      (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace ∧
        (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length ∧
        (∀ r : ℕ, (matQ (ks.rotate r)).trace = (matQ ks).trace) ∧
        (matQ ks.reverse).trace = (matQ ks).trace) ∧
    (∀ {ks : List ℕ}, 2 ≤ ks.length → IsValidPattern ks → IsPrimitivePattern ks →
      IsUnimodular ks →
      (Even ks.length →
        ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks) ∧
      (Odd ks.length →
        (∃! p : ℕ × ℕ, IsPrimitiveMirrorCycle ks.length p ∧
          halvingPatternOf false p ks.length = ks) ∧
        (∀ {v : Fin 2 → ℚ}, forwardWalkQ ks 1 v = v → v 0 < 0 ∧ v 1 < 0) ∧
        (∀ {p : ℕ × ℕ}, IsCycle ks.length p → halvingPatternOf true p ks.length ≠ ks))) := by
  refine ⟨fun hL k hk => ⟨trace_matQ_eq_indepSetSum hL k, card_indepSetsCycle_eq_lucas hL,
    two_pow_div_indepSetSum hL hk, indepSetSum_reverse hL k⟩,
    fun hL hval => ⟨two_pow_div_trace_matQ hL hval, denomD_mod_two_pow hL hval,
      fun r => trace_matQ_rotate _ r, trace_matQ_reverse _⟩,
    fun {ks} hL hval hprim huni => ⟨fun hev => unimodular_criterion_even hL hev hval hprim huni,
      fun hodd => ?_⟩⟩
  have h3 : 3 ≤ ks.length := by
    rcases hodd with ⟨m, hm⟩
    omega
  exact ⟨unimodular_criterion_odd h3 hodd hval hprim huni,
    fun hfix => unimodular_odd_neg_rat_fixed_point h3 hodd huni hfix,
    fun hcyc => unimodular_odd_no_pos_cycle h3 hodd huni hcyc⟩

/-- **Paper Theorem 2 (Sign Law, Per-Length Finiteness, and Unimodular Exponent Bound):**
Exact 1-to-1 bundle matching Theorem 2(1)--(3) of Draft 3. -/
theorem paper_thm2_finiteness :
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsCycle L p →
      0 < denomD (halvingPatternOf true p L) ∧ 3 ^ L < 2 ^ (halvingPatternOf true p L).sum) ∧
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsMirrorCycle L p →
      denomD (halvingPatternOf false p L) < 0) ∧
    (∀ L : ℕ, 1 ≤ L → {p : ℕ × ℕ | IsCycle L p}.Finite) ∧
    (∀ {ks : List ℕ}, 2 ≤ ks.length → IsUnimodular ks →
      ks.sum ≤ ks.length + lucas ks.length - 1) :=
  ⟨fun h => ⟨sign_law_pos h, two_pow_sum_gt_three_pow h⟩,
   fun h => sign_law_neg h,
   fun L hL => finite_cycles_of_length L hL,
   fun hL huni => unimodular_sum_le hL huni⟩

/-- **Paper Proposition 3 (Failure of Per-Length Finiteness for the Mirror Map):**
Exact 1-to-1 bundle matching Proposition 3 of Draft 3. -/
theorem paper_prop3_mirror_contrast :
    (∀ {K : ℕ}, 11 ≤ K → K % 10 = 1 →
      let x := mirrorParam K
      let p0 : ℕ × ℕ := (2 * x - 1, 1)
      11 ∣ 2 ^ (K + 1) + 7 ∧
        11 * x = 2 ^ (K + 1) + 7 ∧
        x % 8 = 5 ∧
        IsPrimitiveMirrorCycle 5 p0 ∧
        halvingPatternOf false p0 5 = [1, 1, 1, 1, K] ∧
        denomD [1, 1, 1, 1, K] = -121 ∧
        mirrorStep p0 = (1, x) ∧
        mirrorStep^[2] p0 = (x, x) ∧
        mirrorStep^[3] p0 = (x, (3 * x - 1) / 2) ∧
        mirrorStep^[4] p0 = ((3 * x - 1) / 2, 2 * x - 1) ∧
        mirrorStep^[5] p0 = p0) ∧
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by
  refine ⟨fun h11 h10 => ?_, mirror_infinite_five_cycles⟩
  have hm := mirror_five_cycle h11 h10
  exact ⟨eleven_dvd_two_pow_add_seven h10, eleven_mul_mirrorParam h10, hm⟩

/-- **Paper Proposition 4 (Smallest Unimodular 12-Cycle and Complete Unimodular Census for Even `L ≤ 12`):**
Exact 1-to-1 bundle matching Proposition 4 of Draft 3:
- `(768247, 3121313)` primitive 12-cycle with pattern `k12`, `S = 20`, `L_12 = 322` independent
  sets summing to `2^20 = 1,048,576`, `D = 1`, least term `768247`.
- Exact Theorem 2(3) caps `L + L_L - 1 = 4, 10, 23, 54, 132, 333` for `L = 2, 4, 6, 8, 10, 12`.
- Complete valid unimodular pattern exclusion (`k ∈ ℤ_{≥ 1}^L`) at even `L ∈ {2, 4, 6, 8, 10}`.
- Distinct reversal twin `(1102001, 4297121)` with pattern `k12Rev` and minimum term `1102001`.
- Complete 2-orbit classification of all unimodular 12-cycles of `T_{+1}`. -/
theorem paper_prop4_witness_12_and_census_le_12 :
    (IsPrimitiveCycle 12 (768247, 3121313) ∧
      halvingPatternOf true (768247, 3121313) 12 = k12 ∧
      k12.sum = 20 ∧
      (matQ k12).trace = 1048576 ∧
      IsUnimodular k12 ∧
      denomD k12 = 1 ∧
      (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1)) ∧
    ((indepSetsCycle 12).card = 322 ∧
      lucas 12 = 322 ∧
      indepSetSum 12 k12Fn = 2 ^ 20) ∧
    (2 + lucas 2 - 1 = 4 ∧ 4 + lucas 4 - 1 = 10 ∧ 6 + lucas 6 - 1 = 23 ∧
      8 + lucas 8 - 1 = 54 ∧ 10 + lucas 10 - 1 = 132 ∧ 12 + lucas 12 - 1 = 333) ∧
    (∀ {L : ℕ}, Even L → 2 ≤ L → L ≤ 10 →
      ∀ {ks : List ℕ}, ks.length = L → IsValidPattern ks → ¬ IsUnimodular ks) ∧
    (IsPrimitiveCycle 12 (1102001, 4297121) ∧
      halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧
      k12Rev.sum = 20 ∧
      IsUnimodular k12Rev ∧
      denomD k12Rev = 1 ∧
      IsCyclicShift k12.reverse k12Rev ∧
      ¬ IsCyclicShift k12 k12Rev ∧
      (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) ∧
      ¬ SameOrbit (768247, 3121313) (1102001, 4297121)) ∧
    (∀ {p : ℕ × ℕ}, IsCycle 12 p → IsUnimodular (halvingPatternOf true p 12) →
      (∃ r < 12, step^[r] p = (768247, 3121313)) ∨
      (∃ r < 12, step^[r] p = (1102001, 4297121))) :=
  ⟨smallest_12_cycle,
   ⟨indepSet_12_exact.1, indepSet_12_exact.2.1, indepSet_12_exact.2.2.1⟩,
   by decide,
   fun {_} hev h2 h10 {_} hlen hval => no_unimodular_even_le_10 hev h2 h10 hlen hval,
   ⟨reversal_twin_12_cycle.1, reversal_twin_12_cycle.2.1, reversal_twin_12_cycle.2.2.1,
    reversal_twin_12_cycle.2.2.2.1, reversal_twin_12_cycle.2.2.2.2.1,
    reversal_twin_12_cycle.2.2.2.2.2.1, reversal_twin_12_cycle.2.2.2.2.2.2.1,
    reversal_twin_12_cycle.2.2.2.2.2.2.2,
    orbits_disjoint_of_ne_min_or_len smallest_12_cycle.1 smallest_12_cycle.2.2.2.2.2.2
      reversal_twin_12_cycle.1 reversal_twin_12_cycle.2.2.2.2.2.2.2 (Or.inr (by decide))⟩,
   fun {_} hcyc huni => unimodular_cycles_L12_exact hcyc huni⟩

private def checkLenAndMin (L minA : ℕ) (ws : List LoopWitness) : Bool :=
  ws.all (fun w => w.len == L && minA ≤ w.a)

private theorem checkLenAndMin_sound {L minA : ℕ} {ws : List LoopWitness}
    (h : checkLenAndMin L minA ws = true) : ∀ w ∈ ws, w.len = L ∧ minA ≤ w.a := by
  intro w hw
  have h1 := List.all_eq_true.mp h w hw
  simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using h1

private theorem checkLenAndMin_append {L minA : ℕ} {l₁ l₂ : List LoopWitness}
    (h₁ : ∀ w ∈ l₁, w.len = L ∧ minA ≤ w.a) (h₂ : ∀ w ∈ l₂, w.len = L ∧ minA ≤ w.a) :
    ∀ w ∈ l₁ ++ l₂, w.len = L ∧ minA ≤ w.a := fun w hw => by
  rcases List.mem_append.mp hw with h | h
  · exact h₁ w h
  · exact h₂ w h

/-- Every archived witness in `loops12..loops36` has exact length `L` and least element `w.a ≥ min_L`
matching the Table 1 per-length minimum elements across all 333 verified cycles. -/
theorem loopsAll333_per_length_bounds :
    (∀ w ∈ loops12, w.len = 12 ∧ 768247 ≤ w.a) ∧
    (∀ w ∈ loops14, w.len = 14 ∧ 7051559 ≤ w.a) ∧
    (∀ w ∈ loops16, w.len = 16 ∧ 73102551 ≤ w.a) ∧
    (∀ w ∈ loops18, w.len = 18 ∧ 729551789 ≤ w.a) ∧
    (∀ w ∈ loops20, w.len = 20 ∧ 7177273775 ≤ w.a) ∧
    (∀ w ∈ loops22, w.len = 22 ∧ 62398364703 ≤ w.a) ∧
    (∀ w ∈ loops24, w.len = 24 ∧ 918725920319 ≤ w.a) ∧
    (∀ w ∈ loops26, w.len = 26 ∧ 10991570958047 ≤ w.a) ∧
    (∀ w ∈ loops28, w.len = 28 ∧ 148176299432591 ≤ w.a) ∧
    (∀ w ∈ loops30, w.len = 30 ∧ 2042530046742771 ≤ w.a) ∧
    (∀ w ∈ loops32, w.len = 32 ∧ 8934629109185893 ≤ w.a) ∧
    (∀ w ∈ loops34, w.len = 34 ∧ 57655742904218627 ≤ w.a) ∧
    (∀ w ∈ loops36, w.len = 36 ∧ 1460685166063904419 ≤ w.a) := by
  refine ⟨checkLenAndMin_sound (by decide), checkLenAndMin_sound (by decide), ?_, ?_, ?_, ?_,
    checkLenAndMin_sound (by decide), checkLenAndMin_sound (by decide),
    checkLenAndMin_sound (by decide), checkLenAndMin_sound (by decide),
    checkLenAndMin_sound (by decide), checkLenAndMin_sound (by decide),
    checkLenAndMin_sound (by decide)⟩
  · unfold loops16
    exact checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_sound (by decide)) (checkLenAndMin_sound (by decide)))
      (checkLenAndMin_sound (by decide))
  · unfold loops18
    exact checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append
        (checkLenAndMin_sound (by decide)) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
      (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide))
  · unfold loops20
    exact checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append
        (checkLenAndMin_sound (by decide)) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
      (checkLenAndMin_sound (by decide))
  · unfold loops22
    exact checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append (checkLenAndMin_append
      (checkLenAndMin_append (checkLenAndMin_append
        (checkLenAndMin_sound (by decide)) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide)))
        (checkLenAndMin_sound (by decide))) (checkLenAndMin_sound (by decide))

/-- **Paper Proposition 5 (333 Verified Pairwise Disjoint Even-Length Unimodular Cycles Through `L = 36`):**
Exact 1-to-1 bundle matching Proposition 5 of Draft 3:
- All 333 entries in `loopsAll333` are verified primitive unimodular (`D = 1`) cycles of `T_{+1}`
  on pairwise disjoint orbits with `3^L < 2^S` and exact minimum element `w.a`.
- Existence of a primitive unimodular (`D = 1`) cycle of `T_{+1}` at every even `12 ≤ L ≤ 36`.
- Exact per-length verified lower-bound counts `[2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]`,
  exact per-length head witnesses, AND attained per-length minima over the archived witnesses (`w.len = L ∧ min_L ≤ w.a`)
  across every archived cycle at `L = 12, 14, ..., 36`.
- Headline `L = 36` witness `(1460685166063904419, 2328020849736368435)` with `k36`, `S = 59`,
  `D = 1`, `3^36 < 2^59`, and least term `1,460,685,166,063,904,419`.
- Reversal-pair closure across all 308 verified loops at `L ∈ {12, 14, 16, 18, 20, 22}`. -/
theorem paper_prop5_census_36 :
    (loopsAll333.length = 333 ∧
      (∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w) ∧
      loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b))) ∧
    (∀ {L : ℕ}, Even L → 12 ≤ L → L ≤ 36 →
      ∃ a b : ℕ, ∃ ks : List ℕ,
        ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧
        halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1) ∧
    (([loops12.length, loops14.length, loops16.length, loops18.length, loops20.length,
      loops22.length, loops24.length, loops26.length, loops28.length, loops30.length,
      loops32.length, loops34.length, loops36.length] =
      [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]) ∧
    ([loops12.head?.map (·.a), loops14.head?.map (·.a), loops16.head?.map (·.a),
      loops18.head?.map (·.a), loops20.head?.map (·.a), loops22.head?.map (·.a),
      loops24.head?.map (·.a), loops26.head?.map (·.a), loops28.head?.map (·.a),
      loops30.head?.map (·.a), loops32.head?.map (·.a), loops34.head?.map (·.a),
      loops36.head?.map (·.a)] =
      [some 768247, some 7051559, some 73102551, some 729551789, some 7177273775,
       some 62398364703, some 918725920319, some 10991570958047, some 148176299432591,
       some 2042530046742771, some 8934629109185893, some 57655742904218627,
       some 1460685166063904419]) ∧
    ((∀ w ∈ loops12, w.len = 12 ∧ 768247 ≤ w.a) ∧
      (∀ w ∈ loops14, w.len = 14 ∧ 7051559 ≤ w.a) ∧
      (∀ w ∈ loops16, w.len = 16 ∧ 73102551 ≤ w.a) ∧
      (∀ w ∈ loops18, w.len = 18 ∧ 729551789 ≤ w.a) ∧
      (∀ w ∈ loops20, w.len = 20 ∧ 7177273775 ≤ w.a) ∧
      (∀ w ∈ loops22, w.len = 22 ∧ 62398364703 ≤ w.a) ∧
      (∀ w ∈ loops24, w.len = 24 ∧ 918725920319 ≤ w.a) ∧
      (∀ w ∈ loops26, w.len = 26 ∧ 10991570958047 ≤ w.a) ∧
      (∀ w ∈ loops28, w.len = 28 ∧ 148176299432591 ≤ w.a) ∧
      (∀ w ∈ loops30, w.len = 30 ∧ 2042530046742771 ≤ w.a) ∧
      (∀ w ∈ loops32, w.len = 32 ∧ 8934629109185893 ≤ w.a) ∧
      (∀ w ∈ loops34, w.len = 34 ∧ 57655742904218627 ≤ w.a) ∧
      (∀ w ∈ loops36, w.len = 36 ∧ 1460685166063904419 ≤ w.a))) ∧
    (IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧
      halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧
      k36.sum = 59 ∧
      IsUnimodular k36 ∧
      denomD k36 = 1 ∧
      3 ^ 36 < 2 ^ 59 ∧
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1)) ∧
    ((loops12.length + loops14.length + loops16.length + loops18.length +
      loops20.length + loops22.length = 308) ∧
      (∀ w ∈ loops12, ∃ u ∈ loops12, IsCyclicShift w.ks.reverse u.ks) ∧
      (∀ w ∈ loops14, ∃ u ∈ loops14, IsCyclicShift w.ks.reverse u.ks) ∧
      (∀ w ∈ loops16, ∃ u ∈ loops16, IsCyclicShift w.ks.reverse u.ks) ∧
      (∀ w ∈ loops18, ∃ u ∈ loops18, IsCyclicShift w.ks.reverse u.ks) ∧
      (∀ w ∈ loops20, ∃ u ∈ loops20, IsCyclicShift w.ks.reverse u.ks) ∧
      (∀ w ∈ loops22, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks)) :=
  ⟨⟨all_333_loops_verified.1, all_333_loops_verified.2, all_333_loops_pairwise_disjoint⟩,
   fun hev h12 h36 => exists_primitive_unimodular_cycle_even_12_to_36 hev h12 h36,
   ⟨table1_verified_counts_and_mins.1, table1_verified_counts_and_mins.2,
    loopsAll333_per_length_bounds⟩,
   headline_L36_cycle,
   reversal_closure_12_to_22⟩

end C04EvenLoops
