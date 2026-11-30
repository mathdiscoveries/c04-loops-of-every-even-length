/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Criterion

import Mathlib.Tactic

/-!
# Proposition 3: Infinite Family of Non-Unimodular 5-Cycles for the Mirror Map `T_{-1}`

Proves Proposition 3 of *Even-Length Cycles Through Length 36 and Per-Length Finiteness for a
Second-Order Collatz Map* (`c04-loops-of-every-even-length`):

For every integer `K ≥ 11` with `K % 10 = 1` (i.e. `K = 10 * m + 1`, `m ≥ 1`):
1. `11 ∣ 2 ^ (K + 1) + 7`, so `x = (2 ^ (K + 1) + 7) / 11` is an exact positive integer
   satisfying `x % 8 = 5` (hence `x` and `(3 * x - 1) / 2` are positive odd integers).
2. Starting from `(2 * x - 1, 1)`, the mirror map `T_{-1}` traces a primitive 5-cycle
   `(2*x - 1, 1, x, x, (3*x - 1)/2)` with exact halving pattern `[1, 1, 1, 1, K]`.
3. `matQ [1, 1, 1, 1, K] = !![16 * 2^K, 44 * 2^K; 44, 120]`,
   `tr(Q) = 2^(K + 4) + 120`, and `D = -121`.
4. Consequently, `T_{-1}` has infinitely many distinct primitive 5-cycles
   (`mirror_infinite_five_cycles`), showing that per-length finiteness (Theorem 2(2)) is
   specific to the `+1` sign.
-/

@[expose] public section

namespace C04EvenLoops

/-- The explicit integer `x(K) = (2^(K + 1) + 7) / 11` from Proposition 3. -/
def mirrorParam (K : ℕ) : ℕ :=
  (2 ^ (K + 1) + 7) / 11

theorem eleven_dvd_two_pow_add_seven {K : ℕ} (hK : K % 10 = 1) :
    11 ∣ 2 ^ (K + 1) + 7 := by
  obtain ⟨m, hm⟩ : ∃ m, K = 10 * m + 1 := ⟨K / 10, by omega⟩
  rw [hm]
  have hmod : 2 ^ (10 * m + 1 + 1) % 11 = 4 := by
    have hpow : 2 ^ (10 * m + 1 + 1) = (2 ^ 10) ^ m * 4 := by
      rw [← pow_mul]; ring
    rw [hpow, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem eleven_mul_mirrorParam {K : ℕ} (hK : K % 10 = 1) :
    11 * mirrorParam K = 2 ^ (K + 1) + 7 :=
  Nat.mul_div_cancel' (eleven_dvd_two_pow_add_seven hK)

theorem mirrorParam_mod_eight {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    mirrorParam K % 8 = 5 := by
  have h11 := eleven_mul_mirrorParam hK
  have h8 : 8 ∣ 2 ^ (K + 1) := by
    have : 2 ^ 3 ∣ 2 ^ (K + 1) := pow_dvd_pow 2 (by omega)
    simpa using this
  omega

theorem mirrorParam_ge_five {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    5 ≤ mirrorParam K := by
  have hmod := mirrorParam_mod_eight hK11 hK
  omega

/-- Exact transfer matrix `Q([1, 1, 1, 1, K]) = N_K N_1^4`. -/
theorem matQ_mirror_five (K : ℕ) :
    matQ [1, 1, 1, 1, K] = !![16 * (2 : ℤ) ^ K, 44 * (2 : ℤ) ^ K; 44, 120] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matQ, matN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Trace of `Q([1, 1, 1, 1, K])` is `2^(K + 4) + 120`. -/
theorem trace_matQ_mirror_five (K : ℕ) :
    (matQ [1, 1, 1, 1, K]).trace = (2 : ℤ) ^ (K + 4) + 120 := by
  rw [matQ_mirror_five]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Denominator `D([1, 1, 1, 1, K]) = -121` for every `K`. -/
theorem denomD_mirror_five (K : ℕ) :
    denomD [1, 1, 1, 1, K] = -121 := by
  unfold denomD
  rw [trace_matQ_mirror_five]
  have hsum : ([1, 1, 1, 1, K] : List ℕ).sum = K + 4 := by simp; omega
  rw [hsum]
  norm_num

/-- **Proposition 3 (Mirror 5-Cycle Family):**
For every `K ≥ 11` with `K % 10 = 1`, setting `x = mirrorParam K = (2^(K + 1) + 7) / 11`,
the pair `(2 * x - 1, 1)` starts a primitive 5-cycle of the mirror map `T_{-1}` with
states `(2*x - 1, 1, x, x, (3*x - 1)/2)`, exact halving pattern `[1, 1, 1, 1, K]`,
and denominator `D = -121`. -/
theorem mirror_five_cycle {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    let x := mirrorParam K
    let p0 : ℕ × ℕ := (2 * x - 1, 1)
    x % 8 = 5 ∧
      IsPrimitiveMirrorCycle 5 p0 ∧
      halvingPatternOf false p0 5 = [1, 1, 1, 1, K] ∧
      denomD [1, 1, 1, 1, K] = -121 ∧
      mirrorStep p0 = (1, x) ∧
      mirrorStep^[2] p0 = (x, x) ∧
      mirrorStep^[3] p0 = (x, (3 * x - 1) / 2) ∧
      mirrorStep^[4] p0 = ((3 * x - 1) / 2, 2 * x - 1) ∧
      mirrorStep^[5] p0 = p0 := by
  intro x p0
  have hx8 : x % 8 = 5 := mirrorParam_mod_eight hK11 hK
  have hx5 : 5 ≤ x := mirrorParam_ge_five hK11 hK
  have h11x : 11 * x = 2 ^ (K + 1) + 7 := eleven_mul_mirrorParam hK
  let y := (3 * x - 1) / 2
  have hy_odd : y % 2 = 1 := by omega
  have hx_odd : x % 2 = 1 := by omega
  have h2x_odd : (2 * x - 1) % 2 = 1 := by omega
  -- Step 1: (2x - 1, 1) -> (1, x), exp 1
  have h1 : stepExpOf false p0 = 1 ∧ stepOf false p0 = (1, x) :=
    stepOf_and_exp_of_eq false (k := 1) (q := x)
      (by simp [stepNumOf, p0]; omega) hx_odd
  -- Step 2: (1, x) -> (x, x), exp 1
  have h2 : stepExpOf false (1, x) = 1 ∧ stepOf false (1, x) = (x, x) :=
    stepOf_and_exp_of_eq false (k := 1) (q := x)
      (by simp [stepNumOf]) hx_odd
  -- Step 3: (x, x) -> (x, y), exp 1
  have h3 : stepExpOf false (x, x) = 1 ∧ stepOf false (x, x) = (x, y) :=
    stepOf_and_exp_of_eq false (k := 1) (q := y)
      (by simp [stepNumOf, y]; omega) hy_odd
  -- Step 4: (x, y) -> (y, 2x - 1), exp 1
  have h4 : stepExpOf false (x, y) = 1 ∧ stepOf false (x, y) = (y, 2 * x - 1) :=
    stepOf_and_exp_of_eq false (k := 1) (q := 2 * x - 1)
      (by simp [stepNumOf, y]; omega) h2x_odd
  -- Step 5: (y, 2x - 1) -> (2x - 1, 1), exp K
  have h5 : stepExpOf false (y, 2 * x - 1) = K ∧ stepOf false (y, 2 * x - 1) = p0 := by
    refine stepOf_and_exp_of_eq false (k := K) (q := 1) ?_ (by decide)
    simp only [stepNumOf, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega
  have hs1 : stepOf false p0 = (1, x) := h1.2
  have hs2 : (stepOf false)^[2] p0 = (x, x) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hs1, h2.2]
  have hs3 : (stepOf false)^[3] p0 = (x, y) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hs2, h3.2]
  have hs4 : (stepOf false)^[4] p0 = (y, 2 * x - 1) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', hs3, h4.2]
  have hs5 : (stepOf false)^[5] p0 = p0 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', hs4, h5.2]
  have hpat : halvingPatternOf false p0 5 = [1, 1, 1, 1, K] := by
    unfold halvingPatternOf
    simp only [List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, Function.iterate_zero_apply,
      Function.iterate_one]
    rw [hs1, hs2, hs3, hs4, h1.1, h2.1, h3.1, h4.1, h5.1]
  have hprim : IsPrimitiveMirrorCycle 5 p0 := by
    refine ⟨⟨by omega, ⟨h2x_odd, rfl⟩, hs5⟩, fun d hd0 hd5 hfix => ?_⟩
    interval_cases d
    · rw [Function.iterate_one, hs1] at hfix
      have := congrArg Prod.fst hfix
      simp [p0] at this; omega
    · rw [hs2] at hfix
      have := congrArg Prod.snd hfix
      simp [p0] at this; omega
    · rw [hs3] at hfix
      have := congrArg Prod.fst hfix
      simp [p0] at this; omega
    · rw [hs4] at hfix
      have := congrArg Prod.snd hfix
      simp [p0] at this; omega
  have hms : ∀ n, mirrorStep^[n] p0 = (stepOf false)^[n] p0 := fun _ => rfl
  refine ⟨hx8, hprim, hpat, denomD_mirror_five K, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs1
  · exact hs2
  · exact hs3
  · exact hs4
  · exact hs5

/-- Corollary of Proposition 3: The mirror map `T_{-1}` has infinitely many distinct
primitive 5-cycles. -/
theorem mirror_infinite_five_cycles :
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by
  let f : ℕ → ℕ × ℕ := fun m => (2 * mirrorParam (10 * (m + 1) + 1) - 1, 1)
  have hmem : ∀ m : ℕ, f m ∈ {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p} := fun m => by
    have hK11 : 11 ≤ 10 * (m + 1) + 1 := by omega
    have hK10 : (10 * (m + 1) + 1) % 10 = 1 := by omega
    exact (mirror_five_cycle hK11 hK10).2.1
  have hstrict : StrictMono (fun m => mirrorParam (10 * (m + 1) + 1)) := by
    intro a b hab
    have ha := eleven_mul_mirrorParam (K := 10 * (a + 1) + 1) (by omega)
    have hb := eleven_mul_mirrorParam (K := 10 * (b + 1) + 1) (by omega)
    have hpow : 2 ^ (10 * (a + 1) + 1 + 1) < 2 ^ (10 * (b + 1) + 1 + 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    linarith
  have hinj : Function.Injective f := by
    intro a b hab
    have hfst := congrArg Prod.fst hab
    simp only [f] at hfst
    have ha5 := mirrorParam_ge_five (K := 10 * (a + 1) + 1) (by omega) (by omega)
    have hb5 := mirrorParam_ge_five (K := 10 * (b + 1) + 1) (by omega) (by omega)
    exact hstrict.injective (by omega)
  exact Set.infinite_of_injective_forall_mem hinj hmem

end C04EvenLoops
