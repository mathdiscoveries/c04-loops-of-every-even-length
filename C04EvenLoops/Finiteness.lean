/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Criterion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Theorem 2: Sign Law, Jensen Floor, Per-Length Finiteness, and Unimodular Exponent Cap

Proves all three parts of Theorem 2 of *Even-Length Cycles Through Length 36 and Per-Length
Finiteness for a Second-Order Collatz Map* (`c04-loops-of-every-even-length`):

1. **Part (1) — Sign law and Jensen floor:**
   - `sign_law_pos`: every cycle of `T_{+1}` of length `L ≥ 1` obeys `0 < D(k)`.
   - `sign_law_neg`: every cycle of `T_{-1}` of length `L ≥ 1` obeys `D(k) < 0`.
   - `two_pow_sum_gt_three_pow`: every cycle of `T_{+1}` of length `L ≥ 1` obeys
     `3 ^ L < 2 ^ S(k)` (proved via the exact polynomial identity
     `(2y + x)^3 - 27 y^2 x = (x - y)^2 (x + 8y) ≥ 0`).
2. **Part (2) — Per-length finiteness (`finite_cycles_of_length`):**
   - For every `L ≥ 1`, `{p : ℕ × ℕ | IsCycle L p}.Finite` (and hence
     `{p : ℕ × ℕ | IsPrimitiveCycle L p}.Finite`).
3. **Part (3) — Carry lemma and explicit unimodular cap:**
   - `carry_lemma_nat` and `carry_lemma_int`: if `N ≥ 1` powers of `2` sum to `2^M` (or `1`),
     every exponent is bounded below by `M - (N - 1)` (or `-(N - 1)`).
   - `unimodular_sum_le`: for every `L ≥ 2`, every valid unimodular pattern `ks` of length `L`
     satisfies `ks.sum ≤ L + lucas L - 1`.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### Part 1(a): Sign Law via 2×2 Real Perron–Frobenius -/

/-- Exact 1-cycle classification for `T_{+1}`: only `(1, 1)` with pattern `[2]`. -/
theorem cycle_len_one_pos {p : ℕ × ℕ} (hcyc : IsCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf true p 1 = [2] := by
  rcases hcyc with ⟨_, hp, hfix⟩
  rw [Function.iterate_one] at hfix
  have hp2 : p.2 = p.1 := by
    have := congrArg Prod.fst hfix
    simpa [stepOf, step] using this
  have hmul := two_pow_stepExpOf_mul_next true p
  rw [hfix, hp2] at hmul
  simp only [stepNumOf, ↓reduceIte, hp2] at hmul
  have hp1_pos : 1 ≤ p.1 := by have := hp.1; omega
  have h2k : 2 ^ stepExpOf true p * p.1 = 3 * p.1 + 1 := by omega
  have hk_ge : 2 ≤ stepExpOf true p := by
    by_contra hlt
    have hk1 := stepExpOf_pos true hp
    have hkeq : stepExpOf true p = 1 := by omega
    rw [hkeq] at h2k
    omega
  have hp1_eq : p.1 = 1 := by
    by_contra hne
    have hp1_ge : 2 ≤ p.1 := by omega
    have hpow4 : 4 ≤ 2 ^ stepExpOf true p := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ stepExpOf true p := Nat.pow_le_pow_right (by omega) hk_ge
    nlinarith
  have hk2 : stepExpOf true p = 2 := by
    rw [hp1_eq] at h2k
    have h4 : 2 ^ stepExpOf true p = 4 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : stepExpOf true p ≤ 1 := by omega
      have : 2 ^ stepExpOf true p ≤ 2 := by
        calc 2 ^ stepExpOf true p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
          _ = 2 := by norm_num
      omega
    · have : 3 ≤ stepExpOf true p := by omega
      have : 8 ≤ 2 ^ stepExpOf true p := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ stepExpOf true p := Nat.pow_le_pow_right (by omega) this
      omega
  refine ⟨Prod.ext hp1_eq (hp2.trans hp1_eq), ?_⟩
  simp [halvingPatternOf, hk2]

/-- Exact 1-cycle classification for `T_{-1}`: only `(1, 1)` with pattern `[1]`. -/
theorem cycle_len_one_neg {p : ℕ × ℕ} (hcyc : IsMirrorCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf false p 1 = [1] := by
  rcases hcyc with ⟨_, hp, hfix⟩
  rw [Function.iterate_one] at hfix
  have hp2 : p.2 = p.1 := by
    have := congrArg Prod.fst hfix
    simpa [stepOf, mirrorStep] using this
  have hmul := two_pow_stepExpOf_mul_next false p
  rw [hfix, hp2] at hmul
  simp only [stepNumOf, Bool.false_eq_true, ↓reduceIte, hp2] at hmul
  have hp1_pos : 1 ≤ p.1 := by have := hp.1; omega
  have h2k : 2 ^ stepExpOf false p * p.1 = 3 * p.1 - 1 := by omega
  have hk1 : stepExpOf false p = 1 := by
    have hge := stepExpOf_pos false hp
    by_contra hne
    have h2 : 2 ≤ stepExpOf false p := by omega
    have h4 : 4 ≤ 2 ^ stepExpOf false p := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ stepExpOf false p := Nat.pow_le_pow_right (by omega) h2
    have hmul4 : 4 * p.1 ≤ 2 ^ stepExpOf false p * p.1 := Nat.mul_le_mul_right p.1 h4
    omega
  have hp1_eq : p.1 = 1 := by
    rw [hk1] at h2k
    omega
  refine ⟨Prod.ext hp1_eq (hp2.trans hp1_eq), ?_⟩
  simp [halvingPatternOf, hk1]

private theorem pf_det_pos {a b c d v0 v1 t0 t1 : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hv0 : 0 < v0) (hv1 : 0 < v1) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hrow0 : (1 - a) * v0 - b * v1 = t0) (hrow1 : -c * v0 + (1 - d) * v1 = t1) :
    0 < 1 - (a + d) + (a * d - b * c) := by
  have hdisc : 0 < (a - d) ^ 2 + 4 * b * c := by positivity
  set s : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt (le_of_lt hdisc)
  set rho : ℝ := (a + d + s) / 2
  set lam2 : ℝ := (a + d - s) / 2
  have hrho_gt_a : a < rho := by
    have h1 : (a - d) ^ 2 < s ^ 2 := by nlinarith
    have h2 : a - d < s := by nlinarith
    dsimp [rho]; linarith
  have hchar : (rho - a) * (rho - d) = b * c := by
    have h1 : (rho - a) * (rho - d) = (s ^ 2 - (a - d) ^ 2) / 4 := by dsimp [rho]; ring
    linarith
  have hdet : (1 - rho) * (1 - lam2) = 1 - (a + d) + (a * d - b * c) := by
    have h1 : (1 - rho) * (1 - lam2) = 1 - (a + d) + ((a + d) ^ 2 - s ^ 2) / 4 := by
      dsimp [rho, lam2]; ring
    linarith
  have huv : 0 < c * v0 + (rho - a) * v1 := by nlinarith
  have hut : 0 < c * t0 + (rho - a) * t1 := by nlinarith
  have heig : (1 - rho) * (c * v0 + (rho - a) * v1) = c * t0 + (rho - a) * t1 := by
    linear_combination c * hrow0 + (rho - a) * hrow1 - v1 * hchar
  have h1rho : 0 < 1 - rho := by nlinarith
  have h1lam : 0 < 1 - lam2 := by
    have hlt : lam2 < rho := by dsimp [rho, lam2]; linarith
    linarith
  rw [← hdet]
  exact mul_pos h1rho h1lam

private theorem pf_det_neg {a b c d v0 v1 t0 t1 : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hv0 : 0 < v0) (hv1 : 0 < v1) (ht0 : 0 < t0) (ht1 : 0 < t1)
    (hrow0 : (1 - a) * v0 - b * v1 = -t0) (hrow1 : -c * v0 + (1 - d) * v1 = -t1)
    (hdet_lt : a * d - b * c < 1) :
    1 - (a + d) + (a * d - b * c) < 0 := by
  have hdisc : 0 < (a - d) ^ 2 + 4 * b * c := by positivity
  set s : ℝ := Real.sqrt ((a - d) ^ 2 + 4 * b * c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = (a - d) ^ 2 + 4 * b * c := Real.sq_sqrt (le_of_lt hdisc)
  set rho : ℝ := (a + d + s) / 2
  set lam2 : ℝ := (a + d - s) / 2
  have hrho_gt_a : a < rho := by
    have h1 : (a - d) ^ 2 < s ^ 2 := by nlinarith
    have h2 : a - d < s := by nlinarith
    dsimp [rho]; linarith
  have hchar : (rho - a) * (rho - d) = b * c := by
    have h1 : (rho - a) * (rho - d) = (s ^ 2 - (a - d) ^ 2) / 4 := by dsimp [rho]; ring
    linarith
  have hdet : (1 - rho) * (1 - lam2) = 1 - (a + d) + (a * d - b * c) := by
    have h1 : (1 - rho) * (1 - lam2) = 1 - (a + d) + ((a + d) ^ 2 - s ^ 2) / 4 := by
      dsimp [rho, lam2]; ring
    linarith
  have hprod : rho * lam2 = a * d - b * c := by
    have h1 : rho * lam2 = ((a + d) ^ 2 - s ^ 2) / 4 := by dsimp [rho, lam2]; ring
    linarith
  have huv : 0 < c * v0 + (rho - a) * v1 := by nlinarith
  have hut : 0 < c * t0 + (rho - a) * t1 := by nlinarith
  have heig : (1 - rho) * (c * v0 + (rho - a) * v1) = -(c * t0 + (rho - a) * t1) := by
    linear_combination c * hrow0 + (rho - a) * hrow1 - v1 * hchar
  have h1rho : 1 - rho < 0 := by nlinarith
  have hlam_lt : lam2 < 1 := by nlinarith
  have h1lam : 0 < 1 - lam2 := by linarith
  rw [← hdet]
  exact mul_neg_of_neg_of_pos h1rho h1lam

/-- **Theorem 2(1) — Sign Law (unified for `T_{+1}` and `T_{-1}`):**
For every cycle of `T_c` (`L ≥ 1`), `D(k) > 0` when `c = +1` and `D(k) < 0` when `c = -1`. -/
theorem sign_law (pos : Bool) {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycleOf pos L p) :
    if pos then 0 < denomD (halvingPatternOf pos p L)
    else denomD (halvingPatternOf pos p L) < 0 := by
  by_cases hL1 : L = 1
  · subst hL1
    cases pos with
    | true =>
      obtain ⟨_, hpat⟩ := cycle_len_one_pos hcyc
      rw [hpat]
      decide
    | false =>
      obtain ⟨_, hpat⟩ := cycle_len_one_neg hcyc
      rw [hpat]
      decide
  · have hL2 : 2 ≤ L := by have := hcyc.1; omega
    set ks := halvingPatternOf pos p L
    have hlen : ks.length = L := halvingPatternOf_length pos p L
    have hlen2 : 2 ≤ ks.length := by omega
    have hval : IsValidPattern ks := halvingPatternOf_valid pos hcyc.2.1 L
    have hS : 2 ≤ ks.sum := by
      have := length_le_sum_of_valid hval; omega
    have hlinQ : (1 - matP ks).mulVec (fun i => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) =
        (signInt pos : ℚ) • transVecQ ks := cycle_fixed_point_forwardWalkQ pos hcyc
    have hb : (0 : ℝ) < (matP ks 0 1 : ℝ) := Rat.cast_pos.mpr (matP_pos hlen2 0 1)
    have hc' : (0 : ℝ) < (matP ks 1 0 : ℝ) := Rat.cast_pos.mpr (matP_pos hlen2 1 0)
    have hv0 : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (by have := hcyc.2.1.1; omega)
    have hv1 : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr (by have := hcyc.2.1.2; omega)
    have ht0 : (0 : ℝ) < (transVecQ ks 0 : ℝ) := Rat.cast_pos.mpr (transVecQ_pos hlen2 0)
    have ht1 : (0 : ℝ) < (transVecQ ks 1 : ℝ) := Rat.cast_pos.mpr (transVecQ_pos hlen2 1)
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hrow0 : (1 - (matP ks 0 0 : ℝ)) * (p.1 : ℝ) - (matP ks 0 1 : ℝ) * (p.2 : ℝ) =
        (signInt pos : ℝ) * (transVecQ ks 0 : ℝ) := by
      have h0Q := congrFun hlinQ 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        ↓reduceIte, h01, h10, Pi.smul_apply, smul_eq_mul, zero_sub, neg_mul] at h0Q
      have h0R := congrArg (Rat.cast : ℚ → ℝ) h0Q
      push_cast at h0R
      linarith
    have hrow1 : -(matP ks 1 0 : ℝ) * (p.1 : ℝ) + (1 - (matP ks 1 1 : ℝ)) * (p.2 : ℝ) =
        (signInt pos : ℝ) * (transVecQ ks 1 : ℝ) := by
      have h1Q := congrFun hlinQ 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
        ↓reduceIte, h10, Pi.smul_apply, smul_eq_mul, zero_sub, neg_mul] at h1Q
      have h1R := congrArg (Rat.cast : ℚ → ℝ) h1Q
      push_cast at h1R
      linarith
    have hdetR : 1 - ((matP ks 0 0 : ℝ) + (matP ks 1 1 : ℝ)) +
        ((matP ks 0 0 : ℝ) * (matP ks 1 1 : ℝ) - (matP ks 0 1 : ℝ) * (matP ks 1 0 : ℝ)) =
        (denomD ks : ℝ) / (2 : ℝ) ^ ks.sum := by
      have hdetQ := det_one_sub_matP ks
      have hdet_exp : (1 - matP ks).det =
          1 - (matP ks 0 0 + matP ks 1 1) +
            (matP ks 0 0 * matP ks 1 1 - matP ks 0 1 * matP ks 1 0) := by
        simp [Matrix.det_fin_two]; ring
      rw [hdet_exp] at hdetQ
      have := congrArg (Rat.cast : ℚ → ℝ) hdetQ
      push_cast at this
      exact this
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ks.sum := by positivity
    cases pos with
    | true =>
      simp only [signInt, ↓reduceIte, Int.cast_one, one_mul] at hrow0 hrow1
      have hpos : (0 : ℝ) < (denomD ks : ℝ) / (2 : ℝ) ^ ks.sum := by
        rw [← hdetR]
        exact pf_det_pos hb hc' hv0 hv1 ht0 ht1 hrow0 hrow1
      have hDpos : (0 : ℝ) < (denomD ks : ℝ) := (div_pos_iff_of_pos_right hpow_pos).mp hpos
      exact_mod_cast hDpos
    | false =>
      simp only [signInt, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at hrow0 hrow1
      have hdetP_R : (matP ks 0 0 : ℝ) * (matP ks 1 1 : ℝ) -
          (matP ks 0 1 : ℝ) * (matP ks 1 0 : ℝ) = (-1 : ℝ) ^ ks.length / (2 : ℝ) ^ ks.sum := by
        have hdetP := det_matP ks
        rw [Matrix.det_fin_two] at hdetP
        have := congrArg (Rat.cast : ℚ → ℝ) hdetP
        push_cast at this
        exact this
      have hneg_le : (-1 : ℝ) ^ ks.length ≤ 1 := by
        rcases Nat.even_or_odd ks.length with hev | hodd
        · rw [Even.neg_one_pow hev]
        · rw [Odd.neg_one_pow hodd]; norm_num
      have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ ks.sum := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ ks.sum := by exact_mod_cast Nat.pow_le_pow_right (by omega) hS
      have hdet_lt : (matP ks 0 0 : ℝ) * (matP ks 1 1 : ℝ) -
          (matP ks 0 1 : ℝ) * (matP ks 1 0 : ℝ) < 1 := by
        rw [hdetP_R, div_lt_one hpow_pos]
        linarith
      have hneg : (denomD ks : ℝ) / (2 : ℝ) ^ ks.sum < 0 := by
        rw [← hdetR]
        exact pf_det_neg hb hc' hv0 hv1 ht0 ht1 hrow0 (by linarith) hdet_lt
      have hDneg : (denomD ks : ℝ) < 0 :=
        (div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2]) |>.1
      exact_mod_cast hDneg

theorem sign_law_pos {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    0 < denomD (halvingPatternOf true p L) := by
  simpa using sign_law true hcyc

theorem sign_law_neg {L : ℕ} {p : ℕ × ℕ} (hcyc : IsMirrorCycle L p) :
    denomD (halvingPatternOf false p L) < 0 := by
  simpa using sign_law false hcyc

/-! ### Part 1(b): Jensen Floor `2^S > 3^L` via Exact Cubic Identity -/

private theorem cubic_amgm_nat (x y : ℕ) : 27 * y ^ 2 * x ≤ (2 * y + x) ^ 3 := by
  have hZ : (27 : ℤ) * (y : ℤ) ^ 2 * (x : ℤ) ≤ (2 * (y : ℤ) + (x : ℤ)) ^ 3 := by
    have hid : (2 * (y : ℤ) + (x : ℤ)) ^ 3 - 27 * (y : ℤ) ^ 2 * (x : ℤ) =
        ((x : ℤ) - (y : ℤ)) ^ 2 * ((x : ℤ) + 8 * (y : ℤ)) := by ring
    have hnn : 0 ≤ ((x : ℤ) - (y : ℤ)) ^ 2 * ((x : ℤ) + 8 * (y : ℤ)) := by positivity
    linarith
  exact_mod_cast hZ

/-- **Theorem 2(1) — Jensen Floor:** Every cycle of `T_{+1}` of length `L ≥ 1` obeys
`3 ^ L < 2 ^ S(k)`. -/
theorem two_pow_sum_gt_three_pow {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    3 ^ L < 2 ^ (halvingPatternOf true p L).sum := by
  rcases hcyc with ⟨hL, hp, hfix⟩
  let x : ℕ → ℕ := fun j => (step^[j] p).1
  let k : ℕ → ℕ := fun j => stepExpOf true (step^[j] p)
  have hx_pos : ∀ j, 0 < x j := fun j => by
    have hodd := isOddPair_stepOf_iterate true hp j
    have : (step^[j] p).1 % 2 = 1 := hodd.1
    dsimp [x]; omega
  have hx_snd : ∀ j, (step^[j] p).2 = x (j + 1) := fun j => by
    change (step^[j] p).2 = (step^[j + 1] p).1
    rw [Function.iterate_succ_apply']
    rfl
  have hx_per : ∀ j, x (j + L) = x j := fun j => by
    dsimp [x]
    rw [Function.iterate_add_apply]
    change (step^[j] ((stepOf true)^[L] p)).1 = _
    rw [hfix]
  have hstep_eq : ∀ j, 2 ^ k j * x (j + 2) = 2 * x (j + 1) + x j + 1 := fun j => by
    have hmul := two_pow_stepExpOf_mul_next true (step^[j] p)
    have hnext : (stepOf true (step^[j] p)).2 = x (j + 2) := by
      have h1 : stepOf true (step^[j] p) = step^[j + 1] p := by
        rw [Function.iterate_succ_apply']; rfl
      rw [h1, hx_snd]
    rw [hnext] at hmul
    simp only [stepNumOf, ↓reduceIte] at hmul
    rw [hx_snd] at hmul
    exact hmul
  have hterm_lt : ∀ j, 27 * x (j + 1) ^ 2 * x j < (2 ^ k j * x (j + 2)) ^ 3 := fun j => by
    rw [hstep_eq j]
    have h1 := cubic_amgm_nat (x j) (x (j + 1))
    have h2 : (2 * x (j + 1) + x j) ^ 3 < (2 * x (j + 1) + x j + 1) ^ 3 :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  -- Product over `j ∈ Finset.range L`
  have hprod_lt :
      (∏ j ∈ Finset.range L, (27 * x (j + 1) ^ 2 * x j)) <
        ∏ j ∈ Finset.range L, (2 ^ k j * x (j + 2)) ^ 3 := by
    have haux : ∀ m, (∏ j ∈ Finset.range (m + 1), (27 * x (j + 1) ^ 2 * x j)) <
        ∏ j ∈ Finset.range (m + 1), (2 ^ k j * x (j + 2)) ^ 3 := fun m => by
      induction m with
      | zero => simpa using hterm_lt 0
      | succ m ih =>
        conv_lhs => rw [Finset.prod_range_succ]
        conv_rhs => rw [Finset.prod_range_succ]
        have hlt := hterm_lt (m + 1)
        have hpos_lhs : 0 < 27 * x (m + 1 + 1) ^ 2 * x (m + 1) := by
          have := hx_pos (m + 1); have := hx_pos (m + 1 + 1); positivity
        have hpos_rhs : 0 < ∏ j ∈ Finset.range (m + 1), (2 ^ k j * x (j + 2)) ^ 3 :=
          Finset.prod_pos fun j _ => by have := hx_pos (j + 2); positivity
        exact lt_trans (Nat.mul_lt_mul_of_pos_right ih hpos_lhs)
          (Nat.mul_lt_mul_of_pos_left hlt hpos_rhs)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    exact haux m
  -- Shift invariance of cyclic products over `Finset.range L`
  have hshift_pos : ∀ f : ℕ → ℕ, f L = f 0 → 0 < f 0 →
      (∏ j ∈ Finset.range L, f (j + 1)) = ∏ j ∈ Finset.range L, f j := by
    intro f hf hf0
    have h1 := Finset.prod_range_succ f L
    have h2 := Finset.prod_range_succ' f L
    rw [hf] at h1
    exact Nat.eq_of_mul_eq_mul_left hf0 (by linarith)
  let P : ℕ := ∏ j ∈ Finset.range L, x j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ => hx_pos j
  have hP1 : (∏ j ∈ Finset.range L, x (j + 1)) = P :=
    hshift_pos x (by simpa using hx_per 0) (hx_pos 0)
  have hP2 : (∏ j ∈ Finset.range L, x (j + 2)) = P := by
    have h1 : (∏ j ∈ Finset.range L, x (j + 1 + 1)) = ∏ j ∈ Finset.range L, x (j + 1) :=
      hshift_pos (fun j => x (j + 1)) (by simpa [add_comm, add_left_comm] using hx_per 1) (hx_pos 1)
    exact h1.trans hP1
  have hsum_k : (∑ j ∈ Finset.range L, k j) = (halvingPatternOf true p L).sum := by
    unfold halvingPatternOf
    have haux : ∀ n, (∑ j ∈ Finset.range n, k j) = ((List.range n).map k).sum := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ih]
    exact haux L
  have hlhs : (∏ j ∈ Finset.range L, (27 * x (j + 1) ^ 2 * x j)) = (3 ^ L) ^ 3 * P ^ 3 := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow, hP1]
    have h27 : 27 ^ L = (3 ^ L) ^ 3 := by
      rw [show (27 : ℕ) = 3 ^ 3 from by norm_num, ← pow_mul, ← pow_mul, mul_comm]
    rw [h27]
    ring
  have hrhs : (∏ j ∈ Finset.range L, (2 ^ k j * x (j + 2)) ^ 3) =
      (2 ^ (halvingPatternOf true p L).sum) ^ 3 * P ^ 3 := by
    simp only [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hP2, hsum_k]
    ring
  rw [hlhs, hrhs] at hprod_lt
  have hcube : (3 ^ L) ^ 3 < (2 ^ (halvingPatternOf true p L).sum) ^ 3 :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  by_contra hle
  push Not at hle
  have := Nat.pow_le_pow_left hle 3
  omega

/-! ### Part 2: Per-Length Finiteness for `T_{+1}` -/

/-- Elementary Ramsey/pigeonhole extraction on `ℕ → ℕ`: every sequence either has a constant
subsequence or tends to `+∞`. -/
private theorem exists_subseq_const_or_atTop (a : ℕ → ℕ) :
    (∃ (c : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, a (φ n) = c) ∨
    (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ a n) := by
  by_cases h : ∃ M : ℕ, {i : ℕ | a i < M}.Infinite
  · left
    rcases h with ⟨M, hinf⟩
    have hunion : {i : ℕ | a i < M} = ⋃ c ∈ (Finset.range M : Set ℕ), {i : ℕ | a i = c} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
      exact ⟨fun hi => ⟨a i, hi, rfl⟩, fun ⟨c, hc, heq⟩ => heq ▸ hc⟩
    rw [hunion] at hinf
    have hfin : (Finset.range M : Set ℕ).Finite := Finset.finite_toSet _
    have hex : ∃ c ∈ (Finset.range M : Set ℕ), {i : ℕ | a i = c}.Infinite := by
      by_contra hall
      push Not at hall
      exact hinf (hfin.biUnion hall)
    obtain ⟨c, _, hcinf⟩ := hex
    refine ⟨c, Nat.nth (fun i => a i = c), Nat.nth_strictMono hcinf, fun n =>
      Nat.nth_mem_of_infinite hcinf n⟩
  · right
    push Not at h
    intro M
    have hfin : {i : ℕ | a i < M}.Finite := h M
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have : n ≤ N := hN hlt
    omega

/-- Coordinate-by-coordinate subsequence extraction for sequences `ℕ → Fin L → ℕ`. -/
private theorem exists_coord_subseq {L : ℕ} (f : ℕ → Fin L → ℕ) :
    ∃ (φ : ℕ → ℕ) (J : Finset (Fin L)) (c : Fin L → ℕ),
      StrictMono φ ∧
      (∀ j ∉ J, ∀ n, f (φ n) j = c j) ∧
      (∀ j ∈ J, ∀ M, ∃ N, ∀ n ≥ N, M ≤ f (φ n) j) := by
  -- Induct on prefix length `m ≤ L`
  have haux : ∀ m (hm : m ≤ L),
      ∃ (φ : ℕ → ℕ) (J : Finset (Fin L)) (c : Fin L → ℕ),
        StrictMono φ ∧
        (∀ j : Fin L, j.val < m → j ∉ J → ∀ n, f (φ n) j = c j) ∧
        (∀ j : Fin L, j.val < m → j ∈ J → ∀ M, ∃ N, ∀ n ≥ N, M ≤ f (φ n) j) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨id, ∅, fun _ => 0, strictMono_id, fun j hj => by omega, fun j hj => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ, J, c, hφ, hconst, hdiv⟩ := ih (by omega)
      let j0 : Fin L := ⟨m, hm⟩
      rcases exists_subseq_const_or_atTop (fun n => f (φ n) j0) with
        ⟨val, ψ, hψ, hψ_eq⟩ | hatTop
      · refine ⟨φ ∘ ψ, J.erase j0, Function.update c j0 val, hφ.comp hψ, ?_, ?_⟩
        · intro j hjlt hjnot n
          by_cases hjeq : j = j0
          · subst hjeq
            simp only [Function.comp_apply, Function.update_self]
            exact hψ_eq n
          · have hltm : j.val < m := by
              have : j.val ≠ m := fun h => hjeq (Fin.ext h)
              omega
            have hjnotJ : j ∉ J := fun hjJ => hjnot (Finset.mem_erase.mpr ⟨hjeq, hjJ⟩)
            simp only [Function.comp_apply, Function.update_of_ne hjeq]
            exact hconst j hltm hjnotJ (ψ n)
        · intro j hjlt hjJ M
          have hne : j ≠ j0 := (Finset.mem_erase.mp hjJ).1
          have hjJ' : j ∈ J := (Finset.mem_erase.mp hjJ).2
          have hltm : j.val < m := by
            have : j.val ≠ m := fun h => hne (Fin.ext h)
            omega
          obtain ⟨N, hN⟩ := hdiv j hltm hjJ' M
          refine ⟨N, fun n hn => hN (ψ n) (le_trans hn (hψ.id_le n))⟩
      · refine ⟨φ, insert j0 J, c, hφ, ?_, ?_⟩
        · intro j hjlt hjnot n
          have hne : j ≠ j0 := fun h => hjnot (h ▸ Finset.mem_insert_self _ _)
          have hjnotJ : j ∉ J := fun hjJ => hjnot (Finset.mem_insert_of_mem hjJ)
          have hltm : j.val < m := by
            have : j.val ≠ m := fun h => hne (Fin.ext h)
            omega
          exact hconst j hltm hjnotJ n
        · intro j hjlt hjJ M
          by_cases hjeq : j = j0
          · subst hjeq; exact hatTop M
          · have hjJ' : j ∈ J := (Finset.mem_insert.mp hjJ).resolve_left hjeq
            have hltm : j.val < m := by
              have : j.val ≠ m := fun h => hjeq (Fin.ext h)
              omega
            exact hdiv j hltm hjJ' M
  obtain ⟨φ, J, c, hφ, hconst, hdiv⟩ := haux L le_rfl
  exact ⟨φ, J, c, hφ, fun j hj => hconst j j.isLt hj, fun j hj => hdiv j j.isLt hj⟩

/-- Crude uniform entry bound on `matP ks` for valid patterns: `0 ≤ P_{ij} ≤ 2 ^ L`. -/
private theorem matP_entry_le_two_pow :
    ∀ {ks : List ℕ}, IsValidPattern ks → ∀ i j : Fin 2, matP ks i j ≤ (2 : ℚ) ^ ks.length
  | [], _, i, j => by
    fin_cases i <;> fin_cases j <;> simp [matP_nil]
  | k :: rest, hval, i, j => by
    have hk : 1 ≤ k := hval k List.mem_cons_self
    have hrest : IsValidPattern rest := fun x hx => hval x (List.mem_cons_of_mem k hx)
    rw [matP_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : matP rest i 0 ≤ (2 : ℚ) ^ rest.length := matP_entry_le_two_pow hrest i 0
    have h1 : matP rest i 1 ≤ (2 : ℚ) ^ rest.length := matP_entry_le_two_pow hrest i 1
    have h0_nn : 0 ≤ matP rest i 0 := by
      rw [matP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (matQQ_nonneg rest i 0)
    have h1_nn : 0 ≤ matP rest i 1 := by
      rw [matP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (matQQ_nonneg rest i 1)
    have h2k_ge : (2 : ℚ) ≤ (2 : ℚ) ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact_mod_cast this
    have hinv_le1 : ((2 : ℚ) ^ k)⁻¹ ≤ 1 := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ k := by linarith
      exact inv_le_one_of_one_le₀ this
    have h2inv_le1 : ((2 : ℚ) ^ k)⁻¹ * 2 ≤ 1 := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact h2k_ge
    simp only [Matrix.smul_apply, smul_eq_mul, List.length_cons, pow_succ]
    fin_cases j
    · simp [matNQ]
      nlinarith
    · simp [matNQ]
      have hcancel : ((2 : ℚ) ^ k)⁻¹ * (2 : ℚ) ^ k = 1 := inv_mul_cancel₀ (by positivity)
      have hmul0 : matP rest i 0 * (((2 : ℚ) ^ k)⁻¹ * (2 : ℚ) ^ k) = matP rest i 0 := by
        rw [hcancel, mul_one]
      nlinarith

/-- Crude uniform entry bound on `transVecQ ks` for valid patterns: `t_i ≤ L * 2 ^ L`. -/
private theorem transVecQ_entry_le :
    ∀ {ks : List ℕ}, IsValidPattern ks → ∀ i : Fin 2,
      transVecQ ks i ≤ (ks.length : ℚ) * (2 : ℚ) ^ ks.length
  | [], _, i => by simp [transVecQ]
  | k :: rest, hval, i => by
    have hk : 1 ≤ k := hval k List.mem_cons_self
    have hrest : IsValidPattern rest := fun x hx => hval x (List.mem_cons_of_mem k hx)
    have hih := transVecQ_entry_le hrest i
    have hP1 := matP_entry_le_two_pow hrest i 1
    have hP1_nn : 0 ≤ matP rest i 1 := by
      rw [matP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (matQQ_nonneg rest i 1)
    have hinv_le : ((2 : ℚ) ^ k)⁻¹ ≤ 1 := by
      have : (1 : ℚ) ≤ (2 : ℚ) ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        exact_mod_cast this
      exact inv_le_one_of_one_le₀ this
    rw [transVecQ, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, mul_one, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one,
      pow_succ]
    have h2pow : (0 : ℚ) ≤ (2 : ℚ) ^ rest.length := by positivity
    nlinarith

/-- Exact normalized independent-set expansion (Equation (5) of the paper):
`I_L(k) / 2^S = ∑_{I ∈ ℐ(C_L)} 2^{-|I|} ∏_{j ∉ I} 2^{1 - k_j}` in `ℝ`. -/
private theorem normalized_indepSetSum_eq {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    (indepSetSum L k : ℝ) / (2 : ℝ) ^ (∑ j : Fin L, k j) =
      ∑ I ∈ indepSetsCycle L,
        (2 : ℝ) ^ (-(I.card : ℤ)) * ∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (k j : ℤ)) := by
  unfold indepSetSum
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hI
  have h2I : 2 * I.card ≤ L := two_mul_card_le_of_isIndepSetCycle hL hI
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hprod : (∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (k j : ℤ))) =
      (2 : ℝ) ^ (∑ j ∈ Iᶜ, (1 - (k j : ℤ))) := by
    have haux : ∀ s : Finset (Fin L),
        (∏ j ∈ s, (2 : ℝ) ^ (1 - (k j : ℤ))) = (2 : ℝ) ^ (∑ j ∈ s, (1 - (k j : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h2ne]
    exact haux Iᶜ
  rw [hprod, ← zpow_add₀ h2ne]
  have hlhs : ((2 ^ (L - 2 * I.card + ∑ j ∈ I, k j) : ℕ) : ℝ) / (2 : ℝ) ^ (∑ j : Fin L, k j) =
      (2 : ℝ) ^ (((L - 2 * I.card + ∑ j ∈ I, k j : ℕ) : ℤ) - ((∑ j : Fin L, k j : ℕ) : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ h2ne]
  rw [hlhs]
  congr 1
  -- Compare integer exponents: `(L - 2|I| + ∑_{j ∈ I} k_j) - ∑_j k_j = -|I| + ∑_{j ∈ Iᶜ} (1 - k_j)`
  have hsum_split : (∑ j ∈ I, k j) + (∑ j ∈ Iᶜ, k j) = ∑ j : Fin L, k j :=
    Finset.sum_add_sum_compl I k
  have hcard_compl : I.card + Iᶜ.card = L := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hsum_rhs : (∑ j ∈ Iᶜ, (1 - (k j : ℤ))) = (Iᶜ.card : ℤ) - ((∑ j ∈ Iᶜ, k j : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_sum]
  rw [hsum_rhs]
  omega

/-- Growth bound along `n` steps of `T_{+1}`: if `p.1, p.2 ≤ B`, then `(step^[n] p).1 ≤ 4^n * (B + 1)`. -/
private theorem step_iterate_le_pow {p : ℕ × ℕ} {B : ℕ} (h1 : p.1 ≤ B) (h2 : p.2 ≤ B) (n : ℕ) :
    (step^[n] p).1 ≤ 4 ^ n * (B + 1) ∧ (step^[n] p).2 ≤ 4 ^ n * (B + 1) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep2 : (step (step^[n] p)).2 ≤ 2 * (step^[n] p).2 + (step^[n] p).1 + 1 := by
      simp only [step, oddPart]
      exact Nat.div_le_self _ _
    have hstep1 : (step (step^[n] p)).1 = (step^[n] p).2 := rfl
    have h4pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · rw [hstep1]; nlinarith [ih.2]
    · nlinarith [ih.1, ih.2]

/-- **Theorem 2(2) (Per-Length Finiteness for `T_{+1}`):**
For every integer `L ≥ 1`, the map `T_{+1}` has only finitely many cycles of length `L`. -/
theorem finite_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsCycle L p}.Finite := by
  by_cases hL1 : L = 1
  · subst hL1
    refine (Set.finite_singleton ((1, 1) : ℕ × ℕ)).subset fun p hp => ?_
    exact (cycle_len_one_pos hp).1
  · have hL2 : 2 ≤ L := by omega
    by_contra hinf
    have hinf' : {p : ℕ × ℕ | IsCycle L p}.Infinite := hinf
    -- Enumerate an injective sequence of distinct cycles of length `L`
    have : Infinite {p : ℕ × ℕ | IsCycle L p} := hinf'.to_subtype
    let emb := Infinite.natEmbedding {p : ℕ × ℕ | IsCycle L p}
    let seq : ℕ → ℕ × ℕ := fun n => (emb n).1
    have hseq_inj : Function.Injective seq := Subtype.val_injective.comp emb.injective
    have hseq_mem : ∀ n, IsCycle L (seq n) := fun n => (emb n).2
    let patFn : ℕ → Fin L → ℕ := fun n j =>
      (halvingPatternOf true (seq n) L)[j.val]'(by rw [halvingPatternOf_length]; exact j.isLt)
    have hpat_ofFn : ∀ n, List.ofFn (patFn n) = halvingPatternOf true (seq n) L := fun n => by
      refine List.ext_getElem (by simp [halvingPatternOf_length]) fun i hi1 hi2 => ?_
      simp [patFn]
    have hpat_inj : Function.Injective patFn := by
      intro m n hmn
      have hlist : halvingPatternOf true (seq m) L = halvingPatternOf true (seq n) L := by
        rw [← hpat_ofFn m, ← hpat_ofFn n, hmn]
      have hDne : denomD (halvingPatternOf true (seq m) L) ≠ 0 :=
        ne_of_gt (sign_law_pos (hseq_mem m))
      exact hseq_inj (cycle_unique_of_denomD_ne_zero true (hseq_mem m) (hseq_mem n) hlist hDne)
    -- Extract coordinatewise convergent/divergent subsequence
    obtain ⟨φ, J, c, hφ, hconst, hdiv⟩ := exists_coord_subseq patFn
    let g : ℕ → Fin L → ℕ := fun n => patFn (φ n)
    let q : ℕ → ℕ × ℕ := fun n => seq (φ n)
    have hq_cyc : ∀ n, IsCycle L (q n) := fun n => hseq_mem (φ n)
    have hg_inj : Function.Injective g := hpat_inj.comp hφ.injective
    have hg_ge1 : ∀ n j, 1 ≤ g n j := fun n j => by
      have hval := halvingPatternOf_valid true (hq_cyc n).2.1 L
      exact hval _ (List.getElem_mem _)
    have hJ_ne : J.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have heq01 : g 0 = g 1 := by
        ext j
        have hj : j ∉ J := by simp [hemp]
        dsimp only [g]
        rw [hconst j hj 0, hconst j hj 1]
      have := hg_inj heq01
      omega
    -- Define normalized trace `Z(g n) = Z_inf + R n`
    let term : (Fin L → ℕ) → Finset (Fin L) → ℝ := fun k I =>
      (2 : ℝ) ^ (-(I.card : ℤ)) * ∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (k j : ℤ))
    let S_good := (indepSetsCycle L).filter (fun I => J ⊆ I)
    let S_bad := (indepSetsCycle L).filter (fun I => ¬ J ⊆ I)
    let Z_inf : ℝ := ∑ I ∈ S_good, term c I
    let R : ℕ → ℝ := fun n => ∑ I ∈ S_bad, term (g n) I
    have hterm_pos : ∀ k I, 0 < term k I := fun k I => by
      dsimp [term]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (-(I.card : ℤ)) := zpow_pos (by norm_num) _
      have h2 : 0 < ∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (k j : ℤ)) :=
        Finset.prod_pos fun j _ => zpow_pos (by norm_num) _
      exact mul_pos h1 h2
    have hZ_split : ∀ n, (indepSetSum L (g n) : ℝ) / (2 : ℝ) ^ (∑ j : Fin L, g n j) = Z_inf + R n := by
      intro n
      rw [normalized_indepSetSum_eq hL2 (g n)]
      have hpart := (Finset.sum_filter_add_sum_filter_not (indepSetsCycle L) (fun I => J ⊆ I)
        (term (g n))).symm
      rw [hpart]
      congr 1
      refine Finset.sum_congr rfl fun I hI => ?_
      have hJI : J ⊆ I := (Finset.mem_filter.mp hI).2
      dsimp [term]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjnotJ : j ∉ J := fun hjJ => (Finset.mem_compl.mp hj) (hJI hjJ)
      dsimp only [g]
      rw [hconst j hjnotJ n]
    have hR_pos : ∀ n, 0 < R n := fun n => by
      have hemp_mem : (∅ : Finset (Fin L)) ∈ S_bad := by
        simp only [S_bad, indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i hi => by simp at hi, ?_⟩
        intro hsub
        rcases hJ_ne with ⟨j0, hj0⟩
        exact Finset.notMem_empty j0 (hsub hj0)
      have hle : term (g n) ∅ ≤ R n :=
        Finset.single_le_sum (fun I _ => le_of_lt (hterm_pos (g n) I)) hemp_mem
      linarith [hterm_pos (g n) ∅]
    -- Split on `1 ≤ Z_inf` vs `Z_inf < 1`
    by_cases hZ1 : 1 ≤ Z_inf
    · -- Case 2: `Z_inf ≥ 1`, so `Z(g 0) > 1`, contradicting Sign Law `D > 0`
      have hgt1 : 1 < (indepSetSum L (g 0) : ℝ) / (2 : ℝ) ^ (∑ j : Fin L, g 0 j) := by
        rw [hZ_split 0]; linarith [hR_pos 0]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ j : Fin L, g 0 j) := by positivity
      have hgt_R : (2 : ℝ) ^ (∑ j : Fin L, g 0 j) < (indepSetSum L (g 0) : ℝ) :=
        (one_lt_div hpow_pos).mp hgt1
      have hgt_N : 2 ^ (∑ j : Fin L, g 0 j) < indepSetSum L (g 0) := by exact_mod_cast hgt_R
      have hgt_Z : (2 : ℤ) ^ (∑ j : Fin L, g 0 j) < (indepSetSum L (g 0) : ℤ) := by
        exact_mod_cast hgt_N
      have htr := trace_matQ_eq_indepSetSum hL2 (g 0)
      have hsum_eq : (List.ofFn (g 0)).sum = ∑ j : Fin L, g 0 j := List.sum_ofFn
      have hD_le : denomD (List.ofFn (g 0)) ≤ 0 := by
        unfold denomD
        rw [htr, hsum_eq, List.length_ofFn]
        have hneg1 : (-1 : ℤ) ^ L ≤ 1 := by
          rcases Nat.even_or_odd L with hev | hodd
          · rw [Even.neg_one_pow hev]
          · rw [Odd.neg_one_pow hodd]; omega
        omega
      have hD_pos : 0 < denomD (List.ofFn (g 0)) := by
        rw [hpat_ofFn (φ 0)]
        exact sign_law_pos (hq_cyc 0)
      omega
    · -- Case 1: `Z_inf < 1`
      push Not at hZ1
      -- Step 1: `R n → 0` and `2^(-S n) → 0`
      let eps : ℝ := (1 - Z_inf) / 4
      have heps : 0 < eps := by dsimp [eps]; linarith
      -- Find `M` large enough that `(S_bad.card + 1) * (1 / 2^M) < eps`
      obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, ((S_bad.card : ℝ) + 1) / (2 : ℝ) ^ M0 < eps := by
        obtain ⟨K, hK⟩ := exists_nat_gt (((S_bad.card : ℝ) + 1) / eps)
        refine ⟨K, ?_⟩
        have hpow_gt : (K : ℝ) < (2 : ℝ) ^ K := by
          exact_mod_cast Nat.lt_two_pow_self
        have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
        rw [div_lt_iff₀ hpos]
        have h1 : ((S_bad.card : ℝ) + 1) < (K : ℝ) * eps := (div_lt_iff₀ heps).mp hK
        nlinarith
      -- Since `J` is finite, find a single `N1` where `∀ j ∈ J, ∀ n ≥ N1, M0 + 1 ≤ g n j`
      have hJ_N : ∃ N1 : ℕ, ∀ j ∈ J, ∀ n ≥ N1, M0 + 1 ≤ g n j := by
        have hex : ∀ j : Fin L, ∃ N : ℕ, j ∈ J → ∀ n ≥ N, M0 + 1 ≤ g n j := fun j => by
          by_cases hj : j ∈ J
          · obtain ⟨N, hN⟩ := hdiv j hj (M0 + 1)
            exact ⟨N, fun _ => hN⟩
          · exact ⟨0, fun h => False.elim (hj h)⟩
        choose N_fn hN_fn using hex
        refine ⟨Finset.univ.sup N_fn, fun j hj n hn => ?_⟩
        exact hN_fn j hj n (le_trans (Finset.le_sup (f := N_fn) (Finset.mem_univ j)) hn)
      obtain ⟨N1, hN1⟩ := hJ_N
      -- For every `n ≥ N1`, `R n < eps` and `1 / 2^(S n) < eps`
      have hR_lt : ∀ n ≥ N1, R n < eps := fun n hn => by
        have hterm_le : ∀ I ∈ S_bad, term (g n) I ≤ 1 / (2 : ℝ) ^ M0 := fun I hI => by
          have hnot : ¬ J ⊆ I := (Finset.mem_filter.mp hI).2
          rw [Finset.not_subset] at hnot
          rcases hnot with ⟨j0, hj0J, hj0notI⟩
          have hj0_compl : j0 ∈ Iᶜ := Finset.mem_compl.mpr hj0notI
          have hcard_le : (2 : ℝ) ^ (-(I.card : ℤ)) ≤ 1 := by
            have : -(I.card : ℤ) ≤ 0 := by omega
            exact zpow_le_one_of_nonpos₀ (by norm_num) this
          have hfac_le1 : ∀ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (g n j : ℤ)) ≤ 1 := fun j _ => by
            have h1 := hg_ge1 n j
            exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
          have hprod_le : (∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (g n j : ℤ))) ≤
              (2 : ℝ) ^ (1 - (g n j0 : ℤ)) := by
            rw [← Finset.mul_prod_erase Iᶜ _ hj0_compl]
            have hprod_le_one : ∀ s : Finset (Fin L),
                (∀ j ∈ s, (2 : ℝ) ^ (1 - (g n j : ℤ)) ≤ 1) →
                (∏ j ∈ s, (2 : ℝ) ^ (1 - (g n j : ℤ))) ≤ 1 := fun s hs => by
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha]
                have ha1 := hs a (Finset.mem_insert_self a s)
                have ha0 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (g n a : ℤ)) :=
                  le_of_lt (zpow_pos (by norm_num) _)
                have hs1 := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
                have hs0 : (0 : ℝ) ≤ ∏ j ∈ s, (2 : ℝ) ^ (1 - (g n j : ℤ)) :=
                  Finset.prod_nonneg fun j _ => le_of_lt (zpow_pos (by norm_num) _)
                nlinarith
            have hrest_le : (∏ j ∈ Iᶜ.erase j0, (2 : ℝ) ^ (1 - (g n j : ℤ))) ≤ 1 :=
              hprod_le_one (Iᶜ.erase j0) (fun j hj => hfac_le1 j (Finset.mem_of_mem_erase hj))
            have h0pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (g n j0 : ℤ)) := zpow_pos (by norm_num) _
            nlinarith
          have hj0_ge : M0 + 1 ≤ g n j0 := hN1 j0 hj0J n hn
          have hj0_le : (2 : ℝ) ^ (1 - (g n j0 : ℤ)) ≤ 1 / (2 : ℝ) ^ M0 := by
            have h1 : (2 : ℝ) ^ (1 - (g n j0 : ℤ)) ≤ (2 : ℝ) ^ (-(M0 : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [zpow_neg, zpow_natCast, inv_eq_one_div] at h1
            exact h1
          dsimp [term]
          have hprod_nn : 0 ≤ ∏ j ∈ Iᶜ, (2 : ℝ) ^ (1 - (g n j : ℤ)) :=
            Finset.prod_nonneg fun j _ => le_of_lt (zpow_pos (by norm_num) _)
          nlinarith
        calc R n = ∑ I ∈ S_bad, term (g n) I := rfl
          _ ≤ ∑ _I ∈ S_bad, (1 / (2 : ℝ) ^ M0) := Finset.sum_le_sum hterm_le
          _ = (S_bad.card : ℝ) / (2 : ℝ) ^ M0 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ < ((S_bad.card : ℝ) + 1) / (2 : ℝ) ^ M0 := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ M0 := by positivity
            exact div_lt_div_of_pos_right (by linarith) hpos
          _ < eps := hM0
      have hpow_lt : ∀ n ≥ N1, 1 / (2 : ℝ) ^ (∑ j : Fin L, g n j) < eps := fun n hn => by
        rcases hJ_ne with ⟨j0, hj0⟩
        have hM : M0 ≤ ∑ j : Fin L, g n j := by
          have h1 := hN1 j0 hj0 n hn
          have h2 : g n j0 ≤ ∑ j : Fin L, g n j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
          omega
        have hle : (2 : ℝ) ^ M0 ≤ (2 : ℝ) ^ (∑ j : Fin L, g n j) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hM
        have h1 : 1 / (2 : ℝ) ^ (∑ j : Fin L, g n j) ≤ 1 / (2 : ℝ) ^ M0 :=
          one_div_le_one_div_of_le (by positivity) hle
        have h2 : 1 / (2 : ℝ) ^ M0 ≤ ((S_bad.card : ℝ) + 1) / (2 : ℝ) ^ M0 :=
          div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ S_bad.card := Nat.cast_nonneg _; linarith)
            (by positivity)
        linarith
      -- Step 2: Uniform lower bound on `det (1 - P^{(n)}) ≥ (1 - Z_inf) / 2` for `n ≥ N1`
      have hdet_ge : ∀ n ≥ N1, (1 - Z_inf) / 2 ≤ ((1 - matP (List.ofFn (g n))).det : ℝ) := fun n hn => by
        have hdetQ := det_one_sub_matP (List.ofFn (g n))
        have hsum_eq : (List.ofFn (g n)).sum = ∑ j : Fin L, g n j := List.sum_ofFn
        have htr := trace_matQ_eq_indepSetSum hL2 (g n)
        have hdetR : ((1 - matP (List.ofFn (g n))).det : ℝ) =
            1 - (indepSetSum L (g n) : ℝ) / (2 : ℝ) ^ (∑ j : Fin L, g n j) +
              (-1 : ℝ) ^ L / (2 : ℝ) ^ (∑ j : Fin L, g n j) := by
          have hcast := congrArg (Rat.cast : ℚ → ℝ) hdetQ
          rw [hcast]
          unfold denomD
          rw [htr, hsum_eq, List.length_ofFn]
          push_cast
          have h2 : (2 : ℝ) ^ (∑ j : Fin L, g n j) ≠ 0 := by positivity
          field_simp [h2]
        rw [hdetR, hZ_split n]
        have hR := hR_lt n hn
        have hp := hpow_lt n hn
        have habs : -(1 / (2 : ℝ) ^ (∑ j : Fin L, g n j)) ≤
            (-1 : ℝ) ^ L / (2 : ℝ) ^ (∑ j : Fin L, g n j) := by
          have hge : (-1 : ℝ) ≤ (-1 : ℝ) ^ L := by
            rcases Nat.even_or_odd L with hev | hodd
            · rw [Even.neg_one_pow hev]; norm_num
            · rw [Odd.neg_one_pow hodd]
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hge (by positivity)
        dsimp [eps] at hR hp
        linarith
      -- Step 3: Uniform bound on starting pairs `q n` for all `n ≥ N1` via adjugate Cramer's rule
      let Cbound : ℝ := (2 / (1 - Z_inf)) * (2 * ((2 : ℝ) ^ L + 1) * ((L : ℝ) * (2 : ℝ) ^ L))
      obtain ⟨B0, hB0⟩ := exists_nat_gt Cbound
      have hq_bdd : ∀ n ≥ N1, (q n).1 ≤ B0 ∧ (q n).2 ≤ B0 := fun n hn => by
        let ks := List.ofFn (g n)
        have hks_eq : ks = halvingPatternOf true (q n) L := hpat_ofFn (φ n)
        have hks_len : ks.length = L := by simp [ks]
        have hks_val : IsValidPattern ks := hks_eq ▸ halvingPatternOf_valid true (hq_cyc n).2.1 L
        have hlinQ := cycle_fixed_point_forwardWalkQ true (hq_cyc n)
        rw [← hks_eq] at hlinQ
        simp only [signInt, ↓reduceIte, Int.cast_one, one_smul] at hlinQ
        let v : Fin 2 → ℚ := fun i => if i = 0 then ((q n).1 : ℚ) else ((q n).2 : ℚ)
        change (1 - matP ks).mulVec v = transVecQ ks at hlinQ
        have hadj := congrArg (fun u => (1 - matP ks).adjugate.mulVec u) hlinQ
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
        have hdet_pos : 0 < ((1 - matP ks).det : ℝ) := by
          have := hdet_ge n hn; linarith
        -- Bound every entry of `(1 - matP ks).adjugate` in absolute value by `2^L + 1`
        have hP_le : ∀ i j : Fin 2, 0 ≤ (matP ks i j : ℝ) ∧ (matP ks i j : ℝ) ≤ (2 : ℝ) ^ L := fun i j => by
          refine ⟨?_, ?_⟩
          · rw [matP, Matrix.smul_apply, smul_eq_mul]
            exact_mod_cast mul_nonneg (by positivity) (matQQ_nonneg ks i j)
          · have h := matP_entry_le_two_pow hks_val i j
            rw [hks_len] at h
            exact_mod_cast h
        have ht_le : ∀ i : Fin 2, 0 ≤ (transVecQ ks i : ℝ) ∧ (transVecQ ks i : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ L := fun i => by
          refine ⟨by exact_mod_cast transVecQ_nonneg ks i, ?_⟩
          have h := transVecQ_entry_le hks_val i
          rw [hks_len] at h
          exact_mod_cast h
        have hcoord : ∀ i : Fin 2, (v i : ℝ) ≤ Cbound := fun i => by
          have hiQ := congrFun hadj i
          have hiR : ((1 - matP ks).det : ℝ) * (v i : ℝ) =
              (((1 - matP ks).adjugate.mulVec (transVecQ ks) i : ℚ) : ℝ) := by
            have := congrArg (Rat.cast : ℚ → ℝ) hiQ
            simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul] at this
            exact this
          have hbound_rhs : (((1 - matP ks).adjugate.mulVec (transVecQ ks) i : ℚ) : ℝ) ≤
              2 * ((2 : ℝ) ^ L + 1) * ((L : ℝ) * (2 : ℝ) ^ L) := by
            have h00 := hP_le 0 0; have h01 := hP_le 0 1; have h10 := hP_le 1 0; have h11 := hP_le 1 1
            have ht0 := ht_le 0; have ht1 := ht_le 1
            fin_cases i
            · have h01 : (0 : Fin 2) ≠ 1 := by decide
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
                Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, h01,
                zero_sub, neg_neg, Matrix.of_apply, Matrix.cons_val',
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              push_cast
              nlinarith
            · have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
                Matrix.sub_apply, Matrix.one_apply, h10, ↓reduceIte, zero_sub, neg_neg,
                Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              push_cast
              nlinarith
          have hdet_lo := hdet_ge n hn
          have hvi_nn : 0 ≤ (v i : ℝ) := by fin_cases i <;> simp [v]
          have hmul_le : ((1 - Z_inf) / 2) * (v i : ℝ) ≤
              2 * ((2 : ℝ) ^ L + 1) * ((L : ℝ) * (2 : ℝ) ^ L) := by
            nlinarith
          have h1Z : 0 < 1 - Z_inf := by linarith
          have hinv : (2 / (1 - Z_inf)) * ((1 - Z_inf) / 2) = 1 := by
            have hne : 1 - Z_inf ≠ 0 := ne_of_gt h1Z
            field_simp [hne]
          have hmul2 := mul_le_mul_of_nonneg_left hmul_le (by positivity : 0 ≤ 2 / (1 - Z_inf))
          rw [← mul_assoc, hinv, one_mul] at hmul2
          exact hmul2
        have h0R : ((q n).1 : ℝ) < (B0 : ℝ) := lt_of_le_of_lt (by simpa [v] using hcoord 0) hB0
        have h1R : ((q n).2 : ℝ) < (B0 : ℝ) := lt_of_le_of_lt (by simpa [v] using hcoord 1) hB0
        exact ⟨le_of_lt (by exact_mod_cast h0R), le_of_lt (by exact_mod_cast h1R)⟩
      -- Step 4: Bound `2^(g n j0) ≤ 3 * M + 1` for `j0 ∈ J`, contradicting `g n j0 → ∞`
      rcases hJ_ne with ⟨j0, hj0⟩
      let M : ℕ := 4 ^ L * (B0 + 1)
      obtain ⟨N2, hN2⟩ := hdiv j0 hj0 (3 * M + 2)
      let n0 : ℕ := max N1 N2
      have hge1 : n0 ≥ N1 := le_max_left _ _
      have hge2 : n0 ≥ N2 := le_max_right _ _
      obtain ⟨hb1, hb2⟩ := hq_bdd n0 hge1
      have hst := step_iterate_le_pow hb1 hb2 j0.val
      have hpow_le : 4 ^ j0.val ≤ 4 ^ L := Nat.pow_le_pow_right (by omega) (le_of_lt j0.isLt)
      have hx0 : (step^[j0.val] (q n0)).1 ≤ M := by
        calc (step^[j0.val] (q n0)).1 ≤ 4 ^ j0.val * (B0 + 1) := hst.1
          _ ≤ 4 ^ L * (B0 + 1) := Nat.mul_le_mul_right _ hpow_le
      have hx1 : (step^[j0.val] (q n0)).2 ≤ M := by
        calc (step^[j0.val] (q n0)).2 ≤ 4 ^ j0.val * (B0 + 1) := hst.2
          _ ≤ 4 ^ L * (B0 + 1) := Nat.mul_le_mul_right _ hpow_le
      have hmul := two_pow_stepExpOf_mul_next true (step^[j0.val] (q n0))
      have hnext_pos : 1 ≤ (stepOf true (step^[j0.val] (q n0))).2 := by
        have hodd := isOddPair_stepOf true (isOddPair_stepOf_iterate true (hq_cyc n0).2.1 j0.val)
        have hodd2 : (stepOf true (step^[j0.val] (q n0))).2 % 2 = 1 := hodd.2
        omega
      have hexp_eq : stepExpOf true (step^[j0.val] (q n0)) = g n0 j0 := by
        dsimp [g, patFn, q]
        rw [halvingPatternOf_getElem true (seq (φ n0)) L j0.val j0.isLt]
        rfl
      rw [hexp_eq] at hmul
      simp only [stepNumOf, ↓reduceIte] at hmul
      have h2_le : 2 ^ g n0 j0 ≤ 3 * M + 1 := by
        calc 2 ^ g n0 j0 = 2 ^ g n0 j0 * 1 := (mul_one _).symm
          _ ≤ 2 ^ g n0 j0 * (stepOf true (step^[j0.val] (q n0))).2 :=
            Nat.mul_le_mul_left _ hnext_pos
          _ = 2 * (step^[j0.val] (q n0)).2 + (step^[j0.val] (q n0)).1 + 1 := hmul
          _ ≤ 3 * M + 1 := by omega
      have hbig : 3 * M + 2 ≤ g n0 j0 := hN2 n0 hge2
      have hlt_pow : g n0 j0 < 2 ^ g n0 j0 := Nat.lt_two_pow_self
      omega

/-- Corollary: For every `L ≥ 1`, `T_{+1}` has only finitely many primitive cycles of length `L`. -/
theorem finite_primitive_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsPrimitiveCycle L p}.Finite :=
  (finite_cycles_of_length L hL).subset fun _ hp => hp.1

/-! ### Part 3: Carry Lemma and Explicit Unimodular Cap `S ≤ L + L_L - 1` -/

private theorem list_sum_map_two_pow_mod_two (m : ℕ) :
    ∀ (l : List ℕ), (∀ x ∈ l, m ≤ x) →
      ((l.map (fun x => 2 ^ (x - m))).sum) % 2 = (l.count m) % 2
  | [], _ => by simp
  | a :: t, hge => by
    have ha : m ≤ a := hge a List.mem_cons_self
    have ht := list_sum_map_two_pow_mod_two m t (fun x hx => hge x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    by_cases hma : a = m
    · subst hma
      simp only [Nat.sub_self, pow_zero, beq_self_eq_true, ↓reduceIte]
      omega
    · have hgt : 1 ≤ a - m := by omega
      have hev : 2 ^ (a - m) % 2 = 0 := by
        have : 2 ∣ 2 ^ (a - m) := dvd_pow_self 2 (by omega)
        omega
      have hbeq : (a == m) = false := beq_false_of_ne hma
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- **Carry Lemma (Pure-`ℕ` Form):** If a nonempty list `l : List ℕ` of exponents satisfies
`∑_{a ∈ l} 2^a = 2^M`, then `M ≤ a + l.length - 1` for every `a ∈ l`. -/
theorem carry_lemma_nat :
    ∀ (n : ℕ) (l : List ℕ) (M : ℕ),
      l.length = n → 1 ≤ n → (l.map (fun x => 2 ^ x)).sum = 2 ^ M →
      ∀ a ∈ l, M ≤ a + n - 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l M hlen hn hsum a ha
    by_cases hn1 : n = 1
    · subst hn1
      match l with
      | [x] =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        have hxM : x = M := Nat.pow_right_injective (by omega : 2 ≤ 2) hsum
        simp only [List.mem_singleton] at ha
        omega
      | [] => simp at hlen
      | _ :: _ :: _ => simp at hlen
    · have hn2 : 2 ≤ n := by omega
      -- Pick the minimum element `m` of `l`
      have hl_ne : l ≠ [] := fun h => by simp [h] at hlen; omega
      obtain ⟨m, hm_mem, hm_le⟩ : ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
        have hne : l.toFinset.Nonempty := by
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hl_ne
          exact ⟨x, by simp⟩
        refine ⟨l.toFinset.min' hne, List.mem_toFinset.mp (Finset.min'_mem _ hne), fun x hx =>
          Finset.min'_le _ x (List.mem_toFinset.mpr hx)⟩
      by_cases hmM : M ≤ m
      · have := hm_le a ha
        omega
      · have hmlt : m < M := by omega
        -- Divide `∑ 2^x = 2^M` by `2^m`
        have hfactor : (l.map (fun x => 2 ^ x)).sum =
            2 ^ m * (l.map (fun x => 2 ^ (x - m))).sum := by
          clear hsum hmlt hmM hn2 hn1 ih a ha hm_mem hl_ne hlen hn
          induction l with
          | nil => simp
          | cons b t iht =>
            have hb : m ≤ b := hm_le b List.mem_cons_self
            have ht := iht (fun x hx => hm_le x (List.mem_cons_of_mem b hx))
            simp only [List.map_cons, List.sum_cons, mul_add, ht]
            congr 1
            rw [← pow_add, Nat.add_sub_of_le hb]
        have hdiv : (l.map (fun x => 2 ^ (x - m))).sum = 2 ^ (M - m) := by
          rw [hfactor] at hsum
          have hpow : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hmlt)]
          rw [hpow] at hsum
          exact Nat.eq_of_mul_eq_mul_left (by positivity) hsum
        have hmod := list_sum_map_two_pow_mod_two m l hm_le
        rw [hdiv] at hmod
        have hev : 2 ^ (M - m) % 2 = 0 := by
          have : 2 ∣ 2 ^ (M - m) := dvd_pow_self 2 (by omega)
          omega
        have hcnt_pos : 1 ≤ l.count m := List.count_pos_iff.mpr hm_mem
        have hcnt2 : 2 ≤ l.count m := by omega
        -- Merge two copies of `2^m` into `2^(m + 1)`
        let l1 := l.erase m
        have hc1 : l1.count m = l.count m - 1 := List.count_erase_self
        have hm2 : m ∈ l1 := List.count_pos_iff.mp (by omega)
        let l2 := l1.erase m
        let l' := (m + 1) :: l2
        have hlen1 : l1.length = l.length - 1 := List.length_erase_of_mem hm_mem
        have hlen2 : l2.length = l1.length - 1 := List.length_erase_of_mem hm2
        have hlen' : l'.length = n - 1 := by
          simp only [l', List.length_cons, hlen2, hlen1, hlen]; omega
        have hperm : l.Perm (m :: m :: l2) :=
          (List.perm_cons_erase hm_mem).trans ((List.perm_cons_erase hm2).cons m)
        have hsum' : (l'.map (fun x => 2 ^ x)).sum = 2 ^ M := by
          have h1 : (l.map (fun x => 2 ^ x)).sum =
              2 ^ m + 2 ^ m + (l2.map (fun x => 2 ^ x)).sum := by
            rw [(hperm.map _).sum_eq]; simp [add_assoc]
          simp only [l', List.map_cons, List.sum_cons]
          have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
          omega
        have hih := ih (n - 1) (by omega) l' M hlen' (by omega) hsum' (m + 1) List.mem_cons_self
        have hma := hm_le a ha
        omega

/-- **Carry Lemma (Paper `ℤ`-Exponent Form):** If `N ≥ 1` integer exponents `e : Fin N → ℤ`
satisfy `∑ r, (2 : ℚ) ^ (e r) = 1`, then `-(N - 1 : ℤ) ≤ e r` for every `r`. -/
theorem carry_lemma_int {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℤ)
    (hsum : ∑ r : Fin N, (2 : ℚ) ^ (e r) = 1) (r : Fin N) :
    -((N : ℤ) - 1) ≤ e r := by
  let M : ℕ := Finset.univ.sup fun i : Fin N => (-(e i)).toNat
  have hshift : ∀ i : Fin N, 0 ≤ e i + (M : ℤ) := fun i => by
    have hle : (-(e i)).toNat ≤ M :=
      Finset.le_sup (f := fun j : Fin N => (-(e j)).toNat) (Finset.mem_univ i)
    omega
  let a : Fin N → ℕ := fun i => (e i + (M : ℤ)).toNat
  have ha_cast : ∀ i : Fin N, (a i : ℤ) = e i + (M : ℤ) := fun i =>
    Int.toNat_of_nonneg (hshift i)
  have hsum_nat : ((List.ofFn a).map (fun x : ℕ => 2 ^ x)).sum = 2 ^ M := by
    have hq : ((((List.ofFn a).map (fun x : ℕ => (2 : ℕ) ^ x)).sum : ℕ) : ℚ) = (2 : ℚ) ^ M := by
      rw [List.map_ofFn, List.sum_ofFn, Nat.cast_sum]
      have hmul := congrArg ((2 : ℚ) ^ M * ·) hsum
      rw [mul_one, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      change (((2 : ℕ) ^ a i : ℕ) : ℚ) = (2 : ℚ) ^ M * (2 : ℚ) ^ (e i)
      push_cast
      rw [← zpow_natCast (2 : ℚ) (a i), ha_cast i, add_comm, zpow_add₀ h2ne, zpow_natCast]
    exact_mod_cast hq
  have hmem : a r ∈ List.ofFn a := List.mem_ofFn.mpr ⟨r, rfl⟩
  have hbd := carry_lemma_nat N (List.ofFn a) M (List.length_ofFn) hN hsum_nat (a r) hmem
  have hcast := ha_cast r
  omega

/-- **Theorem 2(3) (Explicit Unimodular Cap):**
For every `L ≥ 2`, every unimodular pattern `ks` of length `L` satisfies
`S(ks) ≤ L + lucas L - 1`. -/
theorem unimodular_sum_le {ks : List ℕ} (hL : 2 ≤ ks.length) (huni : IsUnimodular ks) :
    ks.sum ≤ ks.length + lucas ks.length - 1 := by
  let L := ks.length
  let k : Fin L → ℕ := fun j => ks[j.val]
  have hof : List.ofFn k = ks := List.ofFn_getElem
  have htr : (indepSetSum L k : ℤ) = (2 : ℤ) ^ ks.sum := by
    rw [← trace_matQ_eq_indepSetSum hL k, hof]
    exact huni
  have htr_nat : indepSetSum L k = 2 ^ ks.sum := by exact_mod_cast htr
  let exps : List ℕ :=
    (indepSetsCycle L).toList.map (fun I => L - 2 * I.card + ∑ j ∈ I, k j)
  have hexps_len : exps.length = lucas L := by
    simp only [exps, List.length_map, Finset.length_toList]
    exact card_indepSetsCycle_eq_lucas hL
  have hlucas_pos : 1 ≤ lucas L := by
    rw [← card_indepSetsCycle_eq_lucas hL]
    have hemp : (∅ : Finset (Fin L)) ∈ indepSetsCycle L := by
      simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi; simp at hi
    exact Finset.card_pos.mpr ⟨∅, hemp⟩
  have hexps_sum : (exps.map (fun x => 2 ^ x)).sum = 2 ^ ks.sum := by
    rw [← htr_nat]
    unfold indepSetSum
    simp only [exps, List.map_map]
    exact Finset.sum_map_toList (indepSetsCycle L)
      (fun I => 2 ^ (L - 2 * I.card + ∑ j ∈ I, k j))
  have hL_mem : L ∈ exps := by
    simp only [exps, List.mem_map, Finset.mem_toList]
    refine ⟨∅, ?_, by simp⟩
    simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi; simp at hi
  exact carry_lemma_nat (lucas L) exps ks.sum hexps_len hlucas_pos hexps_sum L hL_mem

end C04EvenLoops
