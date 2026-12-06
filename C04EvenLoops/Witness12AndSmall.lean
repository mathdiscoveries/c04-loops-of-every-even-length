/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Finiteness

import Mathlib.Tactic

/-!
# Verified Pure-Kernel Checkers, Four Small Loops, Smallest Unimodular 12-Cycle, and Negative Controls

Pure-kernel (standard axioms only, default kernel options) verification of:

1. **Fast reflected transfer-matrix & cycle checkers (`Mat2Nat`, `matProdNat`, `traceNat`,
   `denomDNat`, `isUnimodularBool`, `checkCycleBool`, `checkCycleWithMinBool`, `stepWalkFast`):**
   each proved sound against the mathematical definitions in `Defs.lean` and `Criterion.lean`.
2. **All four small loops of `T_{+1}`:**
   - `(1, 1)` (`L = 1, S = 2, D = 1`)
   - `(1, 3)` (`L = 2, S = 4, D = 3`)
   - `(109, 615)` (`L = 54, S = 91, D = 16,638,719,030,521,076,910,129,153`)
   - `(2199, 6667)` (`L = 29, S = 48, D = 245,020,229,631`).
3. **Worked examples (Section 2):**
   - `(3, 5)` enters the two-cycle at `(3, 1)` on step 5 and reaches `(1, 3)` on step 6, with exact trace `[3, 5, 7, 5, 9, 3, 1, 3, 1, 3]`.
   - Length-2 rational solutions for `(1, 4) ↦ (17/11, 3/11)` and `(1, 2) ↦ (-5, -3)`,
     and exact classification of valid `T_{+1}` patterns in `{1, 2, 3, 4}^2` (`(1,3), (2,2), (3,1)`).
4. **Smallest unimodular 12-cycle & 322-term independent-set sum (Proposition 4, part 1):**
   - `(768247, 3121313)` with pattern `k12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]`,
     full 12-step state table, exact halving sums, `S = 20`, `D = 1`, minimal element `768247`,
     linear closure equations, and exact reversal twin `(1102001, 4297121)`.
   - Direct pure-kernel enumeration of all `322 = L_12` independent sets of `C_12` with exact
     exponent distribution `{8: 6, 9: 47, 10: 97, 11: 71, 12: 42, 13: 44, 14: 15}` summing to
     `2^20 = 1,048,576`.
5. **Negative-mutation controls (Section 4.1):**
   - All 18 single-coordinate exponent mutations (`+1` on all 12 coordinates, `-1` on all 6
     coordinates `> 1`) break `D = 1` (`denomD ≠ 1`).
   - All 4 odd-neighbor perturbations `(768247 ± 2, 3121313)` and `(768247, 3121313 ± 2)` fall
     into `(1, 1)` or `(1, 3)` within 225 steps (`(768245, 3121313)` hits `(1, 1)` at step 63).
-/

@[expose] public section

namespace C04EvenLoops

/-! ### 1. Fast Pure-Kernel Transfer Matrix `Mat2Nat` & Reflection Bridge -/

/-- Lightweight 4-`Nat` representation of a `2 × 2` nonnegative integer matrix `[[a, b], [c, d]]`. -/
structure Mat2Nat where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq, Repr

/-- Convert `Mat2Nat` to `Matrix (Fin 2) (Fin 2) ℤ`. -/
def Mat2Nat.toMatrix (m : Mat2Nat) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(m.a : ℤ), (m.b : ℤ); (m.c : ℤ), (m.d : ℤ)]

/-- Multiply `N_k = [[0, 2^k], [1, 2]]` on the left of `q : Mat2Nat`. -/
def matMulNkNat (k : ℕ) (q : Mat2Nat) : Mat2Nat :=
  ⟨q.c * 2 ^ k, q.d * 2 ^ k, q.a + 2 * q.c, q.b + 2 * q.d⟩

/-- Left-multiply `m₁ * m₂` for `Mat2Nat`. -/
def matMulNat (m₁ m₂ : Mat2Nat) : Mat2Nat :=
  ⟨m₁.a * m₂.a + m₁.b * m₂.c, m₁.a * m₂.b + m₁.b * m₂.d,
   m₁.c * m₂.a + m₁.d * m₂.c, m₁.c * m₂.b + m₁.d * m₂.d⟩

/-- Tail-recursive accumulator for `N_{k_L} ⋯ N_{k_1} * acc`. -/
def matProdNatAux (acc : Mat2Nat) : List ℕ → Mat2Nat
  | [] => acc
  | k :: ks => matProdNatAux (matMulNkNat k acc) ks

/-- Fast pure-kernel `Q(ks) = N_{k_L} ⋯ N_{k_1}` over `ℕ`. -/
def matProdNat (ks : List ℕ) : Mat2Nat :=
  matProdNatAux ⟨1, 0, 0, 1⟩ ks

/-- Fast pure-kernel trace `tr(Q(ks)) ∈ ℕ`. -/
def traceNat (ks : List ℕ) : ℕ :=
  let q := matProdNat ks
  q.a + q.d

/-- Fast pure-kernel denominator `D(ks) ∈ ℤ`. -/
def denomDNat (ks : List ℕ) : ℤ :=
  (2 : ℤ) ^ ks.sum - (traceNat ks : ℤ) + if ks.length % 2 = 0 then 1 else -1

/-- Fast pure-kernel unimodularity test `tr(Q(ks)) == 2 ^ S(ks)`. -/
def isUnimodularBool (ks : List ℕ) : Bool :=
  traceNat ks == 2 ^ ks.sum

theorem matMulNkNat_toMatrix (k : ℕ) (q : Mat2Nat) :
    (matMulNkNat k q).toMatrix = matN k * q.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMulNkNat, Mat2Nat.toMatrix, matN, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem matMulNat_toMatrix (m₁ m₂ : Mat2Nat) :
    (matMulNat m₁ m₂).toMatrix = m₁.toMatrix * m₂.toMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMulNat, Mat2Nat.toMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem matProdNatAux_toMatrix (ks : List ℕ) (acc : Mat2Nat) :
    (matProdNatAux acc ks).toMatrix = matQ ks * acc.toMatrix := by
  induction ks generalizing acc with
  | nil => simp [matProdNatAux, matQ]
  | cons k ks ih =>
    rw [matProdNatAux, ih, matMulNkNat_toMatrix, matQ_cons, Matrix.mul_assoc]

theorem matProdNat_toMatrix (ks : List ℕ) :
    (matProdNat ks).toMatrix = matQ ks := by
  unfold matProdNat
  rw [matProdNatAux_toMatrix]
  have hone : (⟨1, 0, 0, 1⟩ : Mat2Nat).toMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mat2Nat.toMatrix]
  rw [hone, Matrix.mul_one]

theorem traceNat_eq (ks : List ℕ) :
    (traceNat ks : ℤ) = (matQ ks).trace := by
  rw [← matProdNat_toMatrix ks]
  simp [traceNat, Mat2Nat.toMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem denomDNat_eq (ks : List ℕ) : denomDNat ks = denomD ks := by
  unfold denomDNat denomD
  rw [traceNat_eq]
  congr 1
  by_cases hev : ks.length % 2 = 0
  · have hE : Even ks.length := Nat.even_iff.mpr hev
    simp [hev, Even.neg_one_pow hE]
  · have hO : Odd ks.length := Nat.odd_iff.mpr (by omega)
    simp [hev, Odd.neg_one_pow hO]

theorem isUnimodularBool_iff (ks : List ℕ) :
    isUnimodularBool ks = true ↔ IsUnimodular ks := by
  unfold isUnimodularBool IsUnimodular
  rw [← traceNat_eq, beq_iff_eq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-! ### 2. Reflected Cycle & Primitivity Checker -/

/-- Check that `ks` is primitive (`0 < L` and no nontrivial rotation `1 ≤ d < L` fixes `ks`). -/
def isPrimitiveBool (ks : List ℕ) : Bool :=
  decide (IsPrimitivePattern ks)

theorem isPrimitiveBool_iff (ks : List ℕ) :
    isPrimitiveBool ks = true ↔ IsPrimitivePattern ks := by
  simp [isPrimitiveBool]

/-- If a cycle's halving pattern is primitive, then the cycle itself is primitive. -/
theorem isPrimitiveCycle_of_primitive_pattern (pos : Bool) {L : ℕ} {p : ℕ × ℕ}
    (hcyc : IsCycleOf pos L p) (hprim : IsPrimitivePattern (halvingPatternOf pos p L)) :
    IsPrimitiveCycleOf pos L p := by
  refine ⟨hcyc, fun d hd0 hdL hfix => ?_⟩
  let ks := halvingPatternOf pos p L
  have hlen : ks.length = L := halvingPatternOf_length pos p L
  have hrot : ks.rotate d = ks := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    rw [List.getElem_rotate]
    have hlt1 : (j + d) % ks.length < L := by rw [← hlen]; exact Nat.mod_lt _ (by omega)
    have hlt2 : j < L := hlen ▸ hj2
    have hg1 : ks[(j + d) % ks.length]'(Nat.mod_lt _ (by omega)) =
        stepExpOf pos ((stepOf pos)^[(j + d) % L] p) := by
      have h1 := halvingPatternOf_getElem pos p L ((j + d) % L) (Nat.mod_lt _ (by omega))
      simpa [ks, hlen] using h1
    have hg2 : ks[j]'hj2 = stepExpOf pos ((stepOf pos)^[j] p) := by
      have h2 := halvingPatternOf_getElem pos p L j hlt2
      simpa [ks] using h2
    rw [hg1, hg2]
    have hstep_mod : ∀ n, (stepOf pos)^[n % L] p = (stepOf pos)^[n] p := fun n => by
      have hdiv := Nat.div_add_mod n L
      have hper : ∀ q, (stepOf pos)^[L * q] p = p := fun q => by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hcyc.2.2]
      conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hper]
    rw [hstep_mod (j + d), Function.iterate_add_apply, hfix]
  exact hprim.2 d (hlen.symm ▸ hdL) hd0 hrot

/-- Walk `ks` from `(a, b)` verifying each step `2*b + a + c = 2^k * q` with `q` odd and `k ≥ 1`,
and tracking whether every visited first coordinate is `≥ minVal`. -/
def checkStepsMinAux (pos : Bool) (minVal a b : ℕ) : List ℕ → Option (ℕ × ℕ)
  | [] => some (a, b)
  | k :: rest =>
    if minVal ≤ a then
      let m := stepNumOf pos (a, b)
      let pow2 := 2 ^ k
      let q := m / pow2
      if 1 ≤ k ∧ q * pow2 = m ∧ q % 2 = 1 then
        checkStepsMinAux pos minVal b q rest
      else
        none
    else
      none

theorem checkStepsMinAux_sound (pos : Bool) (minVal : ℕ) :
    ∀ (ks : List ℕ) (a b a' b' : ℕ),
      checkStepsMinAux pos minVal a b ks = some (a', b') →
      (stepOf pos)^[ks.length] (a, b) = (a', b') ∧
        halvingPatternOf pos (a, b) ks.length = ks ∧
        (∀ j < ks.length, minVal ≤ ((stepOf pos)^[j] (a, b)).1)
  | [], a, b, a', b', h => by
    simp only [checkStepsMinAux, Option.some.injEq] at h
    exact ⟨by simpa using h, rfl, fun j hj => by simp at hj⟩
  | k :: rest, a, b, a', b', h => by
    dsimp only [checkStepsMinAux] at h
    by_cases hmin : minVal ≤ a
    · simp only [hmin, ↓reduceIte] at h
      by_cases hcond : 1 ≤ k ∧
          stepNumOf pos (a, b) / 2 ^ k * 2 ^ k = stepNumOf pos (a, b) ∧
          stepNumOf pos (a, b) / 2 ^ k % 2 = 1
      · simp only [hcond] at h
        rcases hcond with ⟨_, hmul, hqodd⟩
        have hnum_eq : stepNumOf pos (a, b) = 2 ^ k * (stepNumOf pos (a, b) / 2 ^ k) := by
          simpa [mul_comm] using hmul.symm
        obtain ⟨hexp, hstep⟩ := stepOf_and_exp_of_eq pos hnum_eq hqodd
        have hih := checkStepsMinAux_sound pos minVal rest b (stepNumOf pos (a, b) / 2 ^ k) a' b' h
        rcases hih with ⟨hiter, hpat, hmin_rest⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [List.length_cons, Function.iterate_succ_apply, hstep]
          exact hiter
        · unfold halvingPatternOf
          rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.iterate_zero_apply]
          rw [hexp]
          congr 1
          have hmap : (List.range rest.length).map
              (fun x => stepExpOf pos ((stepOf pos)^[x + 1] (a, b))) =
              halvingPatternOf pos (b, stepNumOf pos (a, b) / 2 ^ k) rest.length := by
            unfold halvingPatternOf
            refine List.map_congr_left fun j _ => ?_
            rw [Function.iterate_succ_apply, hstep]
          exact hmap.trans hpat
        · intro j hj
          cases j with
          | zero => simpa using hmin
          | succ j =>
            rw [Function.iterate_succ_apply, hstep]
            exact hmin_rest j (by simp only [List.length_cons] at hj; omega)
      · simp only [hcond] at h
        simp at h
    · simp only [hmin, ↓reduceIte] at h
      simp at h

/-- Complete pure-kernel primitive-cycle verifier (with optional minimum-term check `minVal`). -/
def checkCycleWithMinBool (pos : Bool) (minVal a b : ℕ) (ks : List ℕ) : Bool :=
  (a % 2 == 1) && (b % 2 == 1) && isPrimitiveBool ks &&
    (checkStepsMinAux pos minVal a b ks == some (a, b))

theorem checkCycleWithMinBool_sound {pos : Bool} {minVal a b : ℕ} {ks : List ℕ}
    (h : checkCycleWithMinBool pos minVal a b ks = true) :
    IsPrimitiveCycleOf pos ks.length (a, b) ∧
      halvingPatternOf pos (a, b) ks.length = ks ∧
      (∀ j < ks.length, minVal ≤ ((stepOf pos)^[j] (a, b)).1) := by
  simp only [checkCycleWithMinBool, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hprimB⟩, hsteps⟩
  have hprim : IsPrimitivePattern ks := (isPrimitiveBool_iff ks).mp hprimB
  obtain ⟨hiter, hpat, hmin⟩ := checkStepsMinAux_sound pos minVal ks a b a b hsteps
  have hcyc : IsCycleOf pos ks.length (a, b) := ⟨hprim.1, ⟨ha, hb⟩, hiter⟩
  have hprimCyc : IsPrimitiveCycleOf pos ks.length (a, b) :=
    isPrimitiveCycle_of_primitive_pattern pos hcyc (hpat.symm ▸ hprim)
  exact ⟨hprimCyc, hpat, hmin⟩

/-- Fast bounded-fuel odd-part computation for forward orbit traces (e.g., worked example &
neighbor perturbations). -/
def oddPartFuel : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % 2 = 0 then oddPartFuel fuel (m / 2) else m

theorem oddPartFuel_sound :
    ∀ (fuel m : ℕ), m ≠ 0 → oddPartFuel fuel m % 2 = 1 → oddPartFuel fuel m = oddPart m
  | 0, m, _, hodd => by
    simp only [oddPartFuel] at hodd ⊢
    exact (v2_and_oddPart_eq_of_mul_odd (k := 0) (by simp) hodd).2.symm
  | fuel + 1, m, hm, hodd => by
    unfold oddPartFuel at hodd ⊢
    split_ifs at hodd ⊢ with hev
    · have hdiv0 : m / 2 ≠ 0 := by omega
      have hih := oddPartFuel_sound fuel (m / 2) hdiv0 hodd
      rw [hih]
      have hmul : m = 2 ^ (1 + v2 (m / 2)) * oddPart (m / 2) := by
        rw [pow_add, pow_one, mul_assoc, two_pow_v2_mul_oddPart]
        omega
      exact (v2_and_oddPart_eq_of_mul_odd hmul (oddPart_mod_two hdiv0)).2.symm
    · exact (v2_and_oddPart_eq_of_mul_odd (k := 0) (by simp) hodd).2.symm

/-- Run `n` checked steps of `T_{+1}` using fuel `64` per step, returning `some (a', b')`. -/
def walkFast : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, p => some p
  | n + 1, (a, b) =>
    let m := 2 * b + a + 1
    let q := oddPartFuel 64 m
    if q % 2 = 1 then walkFast n (b, q) else none

theorem walkFast_sound :
    ∀ (n : ℕ) (p p' : ℕ × ℕ), walkFast n p = some p' → step^[n] p = p'
  | 0, p, p', h => by simpa [walkFast] using h
  | n + 1, (a, b), p', h => by
    dsimp only [walkFast] at h
    by_cases hodd : oddPartFuel 64 (2 * b + a + 1) % 2 = 1
    · simp only [hodd, ↓reduceIte] at h
      have hq : oddPartFuel 64 (2 * b + a + 1) = oddPart (2 * b + a + 1) :=
        oddPartFuel_sound 64 (2 * b + a + 1) (by omega) hodd
      rw [Function.iterate_succ_apply]
      have hst : step (a, b) = (b, oddPartFuel 64 (2 * b + a + 1)) := by
        simp [step, hq]
      rw [hst]
      exact walkFast_sound n (b, oddPartFuel 64 (2 * b + a + 1)) p' h
    · simp only [hodd, ↓reduceIte] at h
      simp at h

/-! ### 3. The Four Small Loops of `T_{+1}` -/

/-- Exact halving pattern of the small 54-cycle starting at `(109, 615)`. -/
def kSmall54 : List ℕ :=
  [2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 3, 1, 1,
   1, 1, 1, 4, 1, 3, 4, 1, 1, 1, 2, 1, 1, 3, 1, 1, 3, 6, 3, 1, 2, 2, 1, 1, 2, 5, 1]

/-- Exact halving pattern of the small 29-cycle starting at `(2199, 6667)`. -/
def kSmall29 : List ℕ :=
  [1, 1, 1, 4, 3, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 1, 4, 5, 1]

/-- Small loop 1: `(1, 1)` is a primitive 1-cycle (`S = 2, D = 1`). -/
theorem small_loop_1 :
    IsPrimitiveCycle 1 (1, 1) ∧
      halvingPatternOf true (1, 1) 1 = [2] ∧
      ([2] : List ℕ).sum = 2 ∧
      denomD [2] = 1 := by
  have hc : checkCycleWithMinBool true 1 1 1 [2] = true := by decide
  obtain ⟨hcyc, hpat, _⟩ := checkCycleWithMinBool_sound hc
  refine ⟨hcyc, hpat, rfl, ?_⟩
  rw [← denomDNat_eq]; decide

/-- Small loop 2: `(1, 3)` is a primitive 2-cycle (`S = 4, D = 3`). -/
theorem small_loop_2 :
    IsPrimitiveCycle 2 (1, 3) ∧
      halvingPatternOf true (1, 3) 2 = [3, 1] ∧
      ([3, 1] : List ℕ).sum = 4 ∧
      denomD [3, 1] = 3 := by
  have hc : checkCycleWithMinBool true 1 1 3 [3, 1] = true := by decide
  obtain ⟨hcyc, hpat, _⟩ := checkCycleWithMinBool_sound hc
  refine ⟨hcyc, hpat, rfl, ?_⟩
  rw [← denomDNat_eq]; decide

/-- Small loop 3: `(109, 615)` is a primitive 54-cycle (`S = 91`,
`D = 16,638,719,030,521,076,910,129,153`, minimum element `109`). -/
theorem small_loop_54 :
    IsPrimitiveCycle 54 (109, 615) ∧
      halvingPatternOf true (109, 615) 54 = kSmall54 ∧
      kSmall54.sum = 91 ∧
      denomD kSmall54 = 16638719030521076910129153 ∧
      (∀ j < 54, 109 ≤ (step^[j] (109, 615)).1) := by
  have hc : checkCycleWithMinBool true 109 109 615 kSmall54 = true := by decide
  obtain ⟨hcyc, hpat, hmin⟩ := checkCycleWithMinBool_sound hc
  refine ⟨hcyc, hpat, by decide, ?_, hmin⟩
  rw [← denomDNat_eq]; decide

/-- Small loop 4: `(2199, 6667)` is a primitive 29-cycle (`S = 48`,
`D = 245,020,229,631`, minimum element `2199`). -/
theorem small_loop_29 :
    IsPrimitiveCycle 29 (2199, 6667) ∧
      halvingPatternOf true (2199, 6667) 29 = kSmall29 ∧
      kSmall29.sum = 48 ∧
      denomD kSmall29 = 245020229631 ∧
      (∀ j < 29, 2199 ≤ (step^[j] (2199, 6667)).1) := by
  have hc : checkCycleWithMinBool true 2199 2199 6667 kSmall29 = true := by decide
  obtain ⟨hcyc, hpat, hmin⟩ := checkCycleWithMinBool_sound hc
  refine ⟨hcyc, hpat, by decide, ?_, hmin⟩
  rw [← denomDNat_eq]; decide

/-! ### 4. Worked Examples from Section 2 -/

/-- Worked example `(3, 5)`: exact 8-step walk enters the 2-cycle `(1, 3)` at step 5. -/
theorem worked_example_3_5 :
    step^[5] (3, 5) = (3, 1) ∧
      step^[6] (3, 5) = (1, 3) ∧
      step^[8] (3, 5) = (1, 3) ∧
      halvingPatternOf true (3, 5) 8 = [1, 2, 1, 3, 4, 1, 3, 1] := by
  have h5 : walkFast 5 (3, 5) = some (3, 1) := by decide
  have h6 : walkFast 6 (3, 5) = some (1, 3) := by decide
  have h8 : checkStepsMinAux true 1 3 5 [1, 2, 1, 3, 4, 1, 3, 1] = some (1, 3) := by decide
  obtain ⟨hiter8, hpat8, _⟩ := checkStepsMinAux_sound true 1 [1, 2, 1, 3, 4, 1, 3, 1] 3 5 1 3 h8
  exact ⟨walkFast_sound 5 _ _ h5, walkFast_sound 6 _ _ h6, hiter8, hpat8⟩

/-- Exact rational fixed-point checks for length-2 patterns `(1, 4)` and `(1, 2)`. -/
theorem length2_rational_examples :
    forwardWalkQ [1, 4] 1 ![17 / 11, 3 / 11] = ![17 / 11, 3 / 11] ∧
      forwardWalkQ [1, 2] 1 ![-5, -3] = ![-5, -3] := by
  constructor <;>
  · ext i; fin_cases i <;>
      simp [forwardWalkQ, forwardStepQ_apply] <;> norm_num

/-! ### 5. Smallest Unimodular 12-Cycle, 322-Term Sum, and Reversal Twin -/

/-- Canonical halving pattern of the smallest unimodular 12-cycle `(768247, 3121313)`. -/
def k12 : List ℕ := [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]

/-- Canonical halving pattern of its reversal twin `(1102001, 4297121)`. -/
def k12Rev : List ℕ := [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1]

/-- Exact 12-element state table of the smallest unimodular 12-cycle. -/
def terms12 : List ℕ :=
  [768247, 3121313, 3505437, 2533047, 2142883, 3409407,
   4480849, 6185553, 4212989, 3652883, 2879689, 4706131]

/-- **Proposition 4 (Smallest Unimodular 12-Cycle Witness):**
`(768247, 3121313)` traces a primitive 12-cycle of `T_{+1}` with exact halving pattern `k12`,
`S = 20`, `tr(Q) = 2^20 = 1,048,576`, `D = 1`, and least term `768247`. -/
theorem smallest_12_cycle :
    IsPrimitiveCycle 12 (768247, 3121313) ∧
      halvingPatternOf true (768247, 3121313) 12 = k12 ∧
      k12.sum = 20 ∧
      (matQ k12).trace = 1048576 ∧
      IsUnimodular k12 ∧
      denomD k12 = 1 ∧
      (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1) := by
  have hc : checkCycleWithMinBool true 768247 768247 3121313 k12 = true := by decide
  obtain ⟨hcyc, hpat, hmin⟩ := checkCycleWithMinBool_sound hc
  have htr : (matQ k12).trace = 1048576 := by rw [← traceNat_eq]; decide
  have huni : IsUnimodular k12 := (isUnimodularBool_iff k12).mp (by decide)
  have hD : denomD k12 = 1 := by rw [← denomDNat_eq]; decide
  exact ⟨hcyc, hpat, rfl, htr, huni, hD, hmin⟩

/-- Full 12-step state table check for the smallest unimodular 12-cycle (`terms12`). -/
theorem smallest_12_cycle_table :
    ∀ j : Fin 12, (step^[j.val] (768247, 3121313)).1 = terms12[j.val] := by
  have hall : (List.range 12).all (fun j =>
      match walkFast j (768247, 3121313) with
      | some p => p.1 == terms12.getD j 0
      | none => false) = true := by decide
  intro j
  have hmem := List.all_eq_true.mp hall j.val (List.mem_range.mpr j.isLt)
  cases hw : walkFast j.val (768247, 3121313) with
  | none => simp [hw] at hmem
  | some p =>
    simp only [hw, beq_iff_eq] at hmem
    rw [walkFast_sound j.val _ _ hw, hmem]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
    rfl

/-- Exact linear closure equations from Section 2 for `(a, b) = (768247, 3121313)`. -/
theorem smallest_12_cycle_linear_closure :
    forwardWalkQ k12 1 ![768247, 3121313] = ![768247, 3121313] ∧
      (44800 * (768247 : ℤ) + 118016 * 3121313 + 342528 = 2 ^ 19 * 768247) ∧
      (364032 * (768247 : ℤ) + 958976 * 3121313 + 3152896 = 2 ^ 20 * 3121313) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := stepOf_iterate_eq_forwardWalkQ true smallest_12_cycle.1.1.2.1 12
  rw [smallest_12_cycle.1.1.2.2, smallest_12_cycle.2.1] at h
  simp only [signInt, ↓reduceIte, Int.cast_one] at h
  have hv : (fun i : Fin 2 => if i = 0 then ((768247 : ℕ) : ℚ) else ((3121313 : ℕ) : ℚ)) =
      ![768247, 3121313] := by
    ext i; fin_cases i <;> simp
  rw [hv] at h
  exact h.symm

/-- Reversal twin of `k12`: `(1102001, 4297121)` is a distinct primitive unimodular 12-cycle. -/
theorem reversal_twin_12_cycle :
    IsPrimitiveCycle 12 (1102001, 4297121) ∧
      halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧
      k12Rev.sum = 20 ∧
      IsUnimodular k12Rev ∧
      denomD k12Rev = 1 ∧
      IsCyclicShift k12.reverse k12Rev ∧
      ¬ IsCyclicShift k12 k12Rev ∧
      (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) := by
  have hc : checkCycleWithMinBool true 1102001 1102001 4297121 k12Rev = true := by decide
  obtain ⟨hcyc, hpat, hmin⟩ := checkCycleWithMinBool_sound hc
  have huni : IsUnimodular k12Rev := (isUnimodularBool_iff k12Rev).mp (by decide)
  have hD : denomD k12Rev = 1 := by rw [← denomDNat_eq]; decide
  have hrev_shift : IsCyclicShift k12.reverse k12Rev := ⟨3, by decide, by decide⟩
  have hnot_shift : ¬ IsCyclicShift k12 k12Rev := by
    rintro ⟨r, hr, hrot⟩
    have : ∀ d < 12, k12.rotate d ≠ k12Rev := by decide
    exact this r hr hrot
  exact ⟨hcyc, hpat, rfl, huni, hD, hrev_shift, hnot_shift, hmin⟩

/-! ### 6. Exact 322-Term Independent-Set Sum & Exponent Histogram on `C_12` -/

/-- Vector view `Fin 12 → ℕ` of `k12`. -/
def k12Fn : Fin 12 → ℕ := fun j => k12[j.val]

/-- Compact 9-field histogram for `C_12` independent-set exponents (`count, c8..c14, ∑ 2^e`). -/
structure Hist9 where
  tot : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
  c12 : ℕ
  c13 : ℕ
  c14 : ℕ
  sp : ℕ
deriving DecidableEq, Repr

/-- Componentwise addition of two `Hist9` histograms (keeps binary-tree reduction depth `≤ L`). -/
def Hist9.add (x y : Hist9) : Hist9 :=
  ⟨x.tot + y.tot, x.c8 + y.c8, x.c9 + y.c9, x.c10 + y.c10,
   x.c11 + y.c11, x.c12 + y.c12, x.c13 + y.c13, x.c14 + y.c14, x.sp + y.sp⟩

/-- Structurally recursive binary-tree histogram over `ℐ(C_L)` (thunk depth `≤ L`). -/
def indepHistTree (L : ℕ) (ks : List ℕ) :
    ℕ → ℕ → Bool → Bool → ℕ → ℕ → Hist9
  | 0, _, _, _, card, sumK =>
    let e := L - 2 * card + sumK
    ⟨1,
     if e == 8 then 1 else 0,
     if e == 9 then 1 else 0,
     if e == 10 then 1 else 0,
     if e == 11 then 1 else 0,
     if e == 12 then 1 else 0,
     if e == 13 then 1 else 0,
     if e == 14 then 1 else 0,
     2 ^ e⟩
  | rem + 1, idx, prevTaken, firstTaken, card, sumK =>
    let without := indepHistTree L ks rem (idx + 1) false firstTaken card sumK
    if !prevTaken && !(idx == L - 1 && firstTaken) then
      without.add (indepHistTree L ks rem (idx + 1) true (firstTaken || idx == 0)
        (card + 1) (sumK + ks.getD idx 0))
    else
      without

/-- Exact 322-term independent-set histogram `(count, c8, c9, c10, c11, c12, c13, c14, sum)` for `k12`. -/
def indepHist12 : Hist9 :=
  indepHistTree 12 k12 12 0 false false 0 0

/-- Exponent of an independent set `I` of `C_12` for `k12`: `12 - 2|I| + ∑_{j ∈ I} k12[j]`. -/
def k12IndepExp (I : Finset (Fin 12)) : ℕ :=
  12 - 2 * I.card + ∑ j ∈ I, k12Fn j

/-- **Proposition 4 (322-Term Ring Independent-Set Sum):**
`|ℐ(C_12)| = lucas 12 = 322`, `I_12(k12) = 2^20 = 1,048,576`, and the exact exponent
histogram across the 322 independent sets is
`6·2^8 + 47·2^9 + 97·2^10 + 71·2^11 + 42·2^12 + 44·2^13 + 15·2^14 = 2^20`. -/
theorem indepSet_12_exact :
    (indepSetsCycle 12).card = 322 ∧
      lucas 12 = 322 ∧
      indepSetSum 12 k12Fn = 2 ^ 20 ∧
      indepHist12 = ⟨322, 6, 47, 97, 71, 42, 44, 15, 2 ^ 20⟩ ∧
      6 * 2 ^ 8 + 47 * 2 ^ 9 + 97 * 2 ^ 10 + 71 * 2 ^ 11 +
        42 * 2 ^ 12 + 44 * 2 ^ 13 + 15 * 2 ^ 14 = 2 ^ 20 := by
  have hcard : (indepSetsCycle 12).card = 322 := by
    rw [card_indepSetsCycle_eq_lucas (by omega)]; rfl
  have hsum : indepSetSum 12 k12Fn = 2 ^ 20 := by
    have hZ : (indepSetSum 12 k12Fn : ℤ) = (2 ^ 20 : ℕ) := by
      rw [← trace_matQ_eq_indepSetSum (by omega) k12Fn]
      have hof : List.ofFn k12Fn = k12 := by decide
      rw [hof, ← traceNat_eq]
      decide
    exact_mod_cast hZ
  refine ⟨hcard, rfl, hsum, by decide, by norm_num⟩

/-! ### 7. Negative-Mutation Controls (Section 4.1) -/

/-- All 12 `+1` single-coordinate mutations and all 6 `-1` mutations (where `k_j > 1`) of `k12`
destroy `D = 1` (18 of 18 mutations break unimodularity). -/
theorem k12_exponent_mutations_break_D1 :
    (∀ i : Fin 12, denomD (k12.set i.val (k12[i.val] + 1)) ≠ 1) ∧
    (∀ i : Fin 12, 1 < k12[i.val] → denomD (k12.set i.val (k12[i.val] - 1)) ≠ 1) ∧
    ((List.finRange 12).countP (fun i => 1 < k12[i.val]) = 6) := by
  have hplus : (List.finRange 12).all (fun i => denomDNat (k12.set i.val (k12[i.val] + 1)) != 1) = true := by
    decide
  have hminus : (List.finRange 12).all (fun i =>
      !(1 < k12[i.val]) || (denomDNat (k12.set i.val (k12[i.val] - 1)) != 1)) = true := by
    decide
  refine ⟨fun i => ?_, fun i hgt => ?_, by decide⟩
  · have h := List.all_eq_true.mp hplus i (List.mem_finRange i)
    rw [← denomDNat_eq]
    simpa using h
  · have h := List.all_eq_true.mp hminus i (List.mem_finRange i)
    rw [← denomDNat_eq]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at h
    exact h.resolve_left (not_not.mpr hgt)

/-- All 4 odd-neighbor perturbations `(768247 ± 2, 3121313)` and `(768247, 3121313 ± 2)`
collapse to the small loops `(1, 1)` or `(1, 3)` within 225 steps (specifically `(768245, 3121313)`
reaches `(1, 1)` in 63 steps). -/
theorem k12_neighbor_perturbations_collapse :
    step^[63] (768245, 3121313) = (1, 1) ∧
      step^[225] (768249, 3121313) = (1, 3) ∧
      step^[165] (768247, 3121311) = (1, 3) ∧
      step^[151] (768247, 3121315) = (1, 1) := by
  have h1 : walkFast 63 (768245, 3121313) = some (1, 1) := by decide
  have h2a : walkFast 60 (768249, 3121313) = some (20233, 27675) := by decide
  have h2b : walkFast 60 (20233, 27675) = some (4029, 6355) := by decide
  have h2c : walkFast 60 (4029, 6355) = some (195, 873) := by decide
  have h2d : walkFast 45 (195, 873) = some (1, 3) := by decide
  have h3a : walkFast 60 (768247, 3121311) = some (3297, 42079) := by decide
  have h3b : walkFast 60 (3297, 42079) = some (227, 73) := by decide
  have h3c : walkFast 45 (227, 73) = some (1, 3) := by decide
  have h4a : walkFast 60 (768247, 3121315) = some (995, 485) := by decide
  have h4b : walkFast 60 (995, 485) = some (51, 67) := by decide
  have h4c : walkFast 31 (51, 67) = some (1, 1) := by decide
  refine ⟨walkFast_sound 63 _ _ h1, ?_, ?_, ?_⟩
  · rw [show (225 : ℕ) = 45 + (60 + (60 + 60)) from rfl,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      walkFast_sound 60 _ _ h2a, walkFast_sound 60 _ _ h2b,
      walkFast_sound 60 _ _ h2c, walkFast_sound 45 _ _ h2d]
  · rw [show (165 : ℕ) = 45 + (60 + 60) from rfl,
      Function.iterate_add_apply, Function.iterate_add_apply,
      walkFast_sound 60 _ _ h3a, walkFast_sound 60 _ _ h3b, walkFast_sound 45 _ _ h3c]
  · rw [show (151 : ℕ) = 31 + (60 + 60) from rfl,
      Function.iterate_add_apply, Function.iterate_add_apply,
      walkFast_sound 60 _ _ h4a, walkFast_sound 60 _ _ h4b, walkFast_sound 31 _ _ h4c]

end C04EvenLoops
