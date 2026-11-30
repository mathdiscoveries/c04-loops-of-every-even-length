/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Tactic

/-!
# Faithful Definitions for `C04EvenLoops` (Second-Order Collatz Map `T_c`)

Formalizes the core objects for *Even-Length Cycles Through Length 36 and Per-Length Finiteness
for a Second-Order Collatz Map* (`c04-loops-of-every-even-length`):

1. **Exact 2-adic valuation and odd part:** `v2`, `oddPart`, with fundamental identities
   `two_pow_v2_mul_oddPart`, `oddPart_mod_two`, and uniqueness `v2_and_oddPart_eq_of_mul_odd`.
2. **Second-order Collatz maps:**
   - `step (a, b) = (b, oddPart (2 * b + a + 1))` (`T_{+1}`, the C04 map)
   - `mirrorStep (a, b) = (b, oddPart (2 * b + a - 1))` (`T_{-1}`, the mirror map)
   - `stepOf (pos : Bool)` unifying both signs (`true` for `+1`, `false` for `-1`).
   - `IsOddPair`, `IsCycleOf`, `IsPrimitiveCycleOf`, `IsCycle`, `IsPrimitiveCycle`,
     `IsMirrorCycle`, `IsPrimitiveMirrorCycle`, `stepExpOf`, `halvingPatternOf`.
3. **Transfer matrices and cycle invariants:**
   - `matN (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ` with rows `(0, 2^k)` and `(1, 2)`
   - `matQ (ks : List ℕ) := N_{k_L} ⋯ N_{k_1}`
   - `denomD (ks : List ℕ) := 2^S - tr(Q) + (-1)^L`
   - `IsValidPattern`, `IsUnimodular`, `IsPrimitivePattern`, `IsCyclicShift`.
4. **Independent sets of the cycle graph `C_L` and Lucas numbers:**
   - `IsIndepSetCycle`, `indepSetsCycle`, `indepSetSum` (`I_L(k)`)
   - `lucas` (`L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`).
5. **Unassumed open conjectures (Conjecture 6):**
   - `C04EvenLoopsConjecture`, `C04CombinatorialConjecture`, `C04OrbitBoundednessConjecture`.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### 1. Exact 2-Adic Valuation and Odd Part -/

/-- Exact 2-adic valuation of a natural number (`v2 0 = 0`; for `m > 0`, the largest `k`
with `2^k ∣ m`). -/
def v2 (m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else if m % 2 = 0 then 1 + v2 (m / 2)
  else 0
termination_by m
decreasing_by omega

/-- Odd part of a natural number: `oddPart m = m / 2^(v2 m)`. -/
def oddPart (m : ℕ) : ℕ :=
  m / 2 ^ v2 m

theorem v2_zero : v2 0 = 0 := by
  rw [v2]
  simp

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by
  rw [v2]
  have hne : m ≠ 0 := by omega
  have hmod : m % 2 ≠ 0 := by omega
  simp [hne, hmod]

theorem v2_two_mul {m : ℕ} (hm : m ≠ 0) : v2 (2 * m) = 1 + v2 m := by
  rw [v2]
  have hne : 2 * m ≠ 0 := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  simp [hne, hmod]

theorem v2_two_pow_mul {k q : ℕ} (hq : q % 2 = 1) : v2 (2 ^ k * q) = k := by
  induction k with
  | zero =>
    simp [v2_of_odd hq]
  | succ k ih =>
    have hq0 : q ≠ 0 := by omega
    have hmul : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by ring
    have hne : 2 ^ k * q ≠ 0 := Nat.mul_ne_zero (by positivity) hq0
    rw [hmul, v2_two_mul hne, ih]
    omega

theorem two_pow_v2_dvd (m : ℕ) : 2 ^ v2 m ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases hev : m % 2 = 0
      · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
        have hrec : v2 m = 1 + v2 (m / 2) := by
          rw [v2]; simp [h0, hev]
        rw [hrec, pow_add, pow_one]
        obtain ⟨q, hq⟩ := ih (m / 2) hlt
        refine ⟨q, ?_⟩
        have hm2 : m = 2 * (m / 2) := by omega
        calc
          m = 2 * (m / 2) := hm2
          _ = 2 * (2 ^ v2 (m / 2) * q) := congrArg (2 * ·) hq
          _ = 2 * 2 ^ v2 (m / 2) * q := by ring
      · have hrec : v2 m = 0 := by
          rw [v2]; simp [h0, hev]
        simp [hrec]

theorem two_pow_v2_mul_oddPart (m : ℕ) : 2 ^ v2 m * oddPart m = m := by
  unfold oddPart
  exact Nat.mul_div_cancel' (two_pow_v2_dvd m)

theorem oddPart_mod_two {m : ℕ} (hm : m ≠ 0) : oddPart m % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hev : m % 2 = 0
    · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hdiv0 : m / 2 ≠ 0 := by omega
      have hrec : v2 m = 1 + v2 (m / 2) := by
        rw [v2]; simp [hm, hev]
      have hodd : oddPart m = oddPart (m / 2) := by
        unfold oddPart
        rw [hrec, pow_add, pow_one, Nat.div_div_eq_div_mul]
      rw [hodd]
      exact ih (m / 2) hlt hdiv0
    · have hrec : v2 m = 0 := by
        rw [v2]; simp [hm, hev]
      unfold oddPart
      rw [hrec, pow_zero, Nat.div_one]
      omega

theorem oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by
  have h := oddPart_mod_two hm
  omega

theorem v2_and_oddPart_eq_of_mul_odd {m k q : ℕ} (heq : m = 2 ^ k * q) (hq : q % 2 = 1) :
    v2 m = k ∧ oddPart m = q := by
  have hv : v2 m = k := by
    rw [heq]
    exact v2_two_pow_mul hq
  refine ⟨hv, ?_⟩
  unfold oddPart
  rw [hv, heq, Nat.mul_div_cancel_left _ (by positivity)]

theorem v2_pos_of_even {m : ℕ} (hm : m ≠ 0) (hev : m % 2 = 0) : 1 ≤ v2 m := by
  rw [v2]
  simp [hm, hev]

/-! ### 2. The Second-Order Collatz Maps `T_{+1}` and `T_{-1}` -/

/-- A state `(a, b) ∈ ℕ × ℕ` is a valid positive odd pair iff both coordinates are odd
(hence automatically `≥ 1`). -/
def IsOddPair (p : ℕ × ℕ) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1

/-- One step of the main second-order Collatz map `T_{+1}` (C04):
`(x_{n-1}, x_n) ↦ (x_n, oddPart (2 * x_n + x_{n-1} + 1))`. -/
def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, oddPart (2 * p.2 + p.1 + 1))

/-- One step of the mirror map `T_{-1}`:
`(x_{n-1}, x_n) ↦ (x_n, oddPart (2 * x_n + x_{n-1} - 1))`. -/
def mirrorStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, oddPart (2 * p.2 + p.1 - 1))

/-- Unified signed map `T_c`: `pos = true` gives `T_{+1}` (`c = +1`),
`pos = false` gives `T_{-1}` (`c = -1`). -/
def stepOf (pos : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if pos then step p else mirrorStep p

/-- Integer sign parameter `c ∈ {+1, -1}` corresponding to `pos : Bool`. -/
def signInt (pos : Bool) : ℤ :=
  if pos then 1 else -1

/-- Numerator `2 * b + a + c` before dividing out powers of `2`. -/
def stepNumOf (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  if pos then 2 * p.2 + p.1 + 1 else 2 * p.2 + p.1 - 1

/-- Exact halving exponent `k = v2 (2 * b + a + c)` at state `(a, b)`. -/
def stepExpOf (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  v2 (stepNumOf pos p)

/-- Halving pattern `(k_1, ..., k_L)` along `L` steps from state `p`. -/
def halvingPatternOf (pos : Bool) (p : ℕ × ℕ) (L : ℕ) : List ℕ :=
  (List.range L).map fun j => stepExpOf pos ((stepOf pos)^[j] p)

theorem stepNumOf_pos_and_even (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    2 ≤ stepNumOf pos p ∧ stepNumOf pos p % 2 = 0 := by
  rcases hp with ⟨h1, h2⟩
  cases pos <;> simp only [stepNumOf, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem stepNumOf_cast_int (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    (stepNumOf pos p : ℤ) = 2 * (p.2 : ℤ) + (p.1 : ℤ) + signInt pos := by
  rcases hp with ⟨h1, h2⟩
  cases pos <;> simp only [stepNumOf, signInt, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem stepExpOf_pos (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    1 ≤ stepExpOf pos p := by
  obtain ⟨hge, hev⟩ := stepNumOf_pos_and_even pos hp
  exact v2_pos_of_even (by omega) hev

theorem isOddPair_stepOf (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    IsOddPair (stepOf pos p) := by
  obtain ⟨hge, _⟩ := stepNumOf_pos_and_even pos hp
  cases pos <;> simp only [stepOf, step, mirrorStep, ↓reduceIte, Bool.false_eq_true]
  · simp only [stepNumOf, Bool.false_eq_true, ↓reduceIte] at hge
    exact ⟨hp.2, oddPart_mod_two (by omega)⟩
  · simp only [stepNumOf, ↓reduceIte] at hge
    exact ⟨hp.2, oddPart_mod_two (by omega)⟩

theorem isOddPair_stepOf_iterate (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    IsOddPair ((stepOf pos)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isOddPair_stepOf pos ih

theorem stepOf_eq_pair (pos : Bool) (p : ℕ × ℕ) :
    stepOf pos p = (p.2, oddPart (stepNumOf pos p)) := by
  cases pos <;> rfl

theorem two_pow_stepExpOf_mul_next (pos : Bool) (p : ℕ × ℕ) :
    2 ^ stepExpOf pos p * (stepOf pos p).2 = stepNumOf pos p := by
  rw [stepOf_eq_pair]
  exact two_pow_v2_mul_oddPart (stepNumOf pos p)

theorem stepOf_and_exp_of_eq (pos : Bool) {p : ℕ × ℕ} {k q : ℕ}
    (heq : stepNumOf pos p = 2 ^ k * q) (hq : q % 2 = 1) :
    stepExpOf pos p = k ∧ stepOf pos p = (p.2, q) := by
  obtain ⟨hv, ho⟩ := v2_and_oddPart_eq_of_mul_odd heq hq
  exact ⟨hv, by rw [stepOf_eq_pair, ho]⟩

/-- Periodic orbit (not necessarily minimal period) of `T_c` of length `L > 0`. -/
def IsCycleOf (pos : Bool) (L : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < L ∧ IsOddPair p ∧ (stepOf pos)^[L] p = p

/-- Primitive cycle of `T_c` of exact minimal period `L > 0`. -/
def IsPrimitiveCycleOf (pos : Bool) (L : ℕ) (p : ℕ × ℕ) : Prop :=
  IsCycleOf pos L p ∧ ∀ d, 0 < d → d < L → (stepOf pos)^[d] p ≠ p

/-- Periodic orbit of `T_{+1}` (C04) of length `L`. -/
abbrev IsCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsCycleOf true L p

/-- Primitive cycle of `T_{+1}` (C04) of exact minimal period `L`. -/
abbrev IsPrimitiveCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsPrimitiveCycleOf true L p

/-- Periodic orbit of the mirror map `T_{-1}` of length `L`. -/
abbrev IsMirrorCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsCycleOf false L p

/-- Primitive cycle of the mirror map `T_{-1}` of exact minimal period `L`. -/
abbrev IsPrimitiveMirrorCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsPrimitiveCycleOf false L p

theorem halvingPatternOf_length (pos : Bool) (p : ℕ × ℕ) (L : ℕ) :
    (halvingPatternOf pos p L).length = L := by
  simp [halvingPatternOf]

theorem halvingPatternOf_getElem (pos : Bool) (p : ℕ × ℕ) (L : ℕ) (j : ℕ) (hj : j < L) :
    (halvingPatternOf pos p L)[j]'(by simpa [halvingPatternOf_length] using hj) =
      stepExpOf pos ((stepOf pos)^[j] p) := by
  simp [halvingPatternOf]

/-! ### 3. Transfer Matrices, Cycle Denominator `D`, and Pattern Predicates -/

/-- The `2 × 2` integer transfer matrix `N_k = [[0, 2^k], [1, 2]]`. -/
def matN (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, (2 : ℤ) ^ k; 1, 2]

/-- Product transfer matrix `Q(k_1, ..., k_L) = N_{k_L} ⋯ N_{k_1}`. -/
def matQ : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | k :: ks => matQ ks * matN k

theorem matQ_nil : matQ [] = 1 := rfl

theorem matQ_cons (k : ℕ) (ks : List ℕ) : matQ (k :: ks) = matQ ks * matN k := rfl

theorem matQ_append (ks₁ ks₂ : List ℕ) : matQ (ks₁ ++ ks₂) = matQ ks₂ * matQ ks₁ := by
  induction ks₁ with
  | nil => simp [matQ]
  | cons k ks₁ ih =>
    simp only [List.cons_append, matQ_cons, ih, Matrix.mul_assoc]

theorem matQ_singleton (k : ℕ) : matQ [k] = matN k := by
  simp [matQ]

theorem matQ_concat (ks : List ℕ) (k : ℕ) : matQ (ks ++ [k]) = matN k * matQ ks := by
  rw [matQ_append, matQ_singleton]

/-- Determinant of `N_k` is `-2^k`. -/
theorem det_matN (k : ℕ) : (matN k).det = -((2 : ℤ) ^ k) := by
  simp [matN, Matrix.det_fin_two]

/-- Determinant of `Q(k)` is `(-1)^L * 2^S`. -/
theorem det_matQ (ks : List ℕ) :
    (matQ ks).det = (-1 : ℤ) ^ ks.length * (2 : ℤ) ^ ks.sum := by
  induction ks with
  | nil => simp [matQ]
  | cons k ks ih =>
    rw [matQ_cons, Matrix.det_mul, ih, det_matN, List.length_cons, List.sum_cons,
      pow_succ, pow_add]
    ring

/-- The cycle-equation denominator `D(k) = 2^S - tr(Q(k)) + (-1)^L`. -/
def denomD (ks : List ℕ) : ℤ :=
  (2 : ℤ) ^ ks.sum - (matQ ks).trace + (-1 : ℤ) ^ ks.length

/-- Every halving exponent in a valid pattern is at least `1`. -/
def IsValidPattern (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, 1 ≤ k

/-- A pattern `k` is unimodular iff `tr(Q(k)) = 2^S(k)` (equivalently `D(k) = (-1)^L`). -/
def IsUnimodular (ks : List ℕ) : Prop :=
  (matQ ks).trace = (2 : ℤ) ^ ks.sum

theorem isUnimodular_iff_denomD (ks : List ℕ) :
    IsUnimodular ks ↔ denomD ks = (-1 : ℤ) ^ ks.length := by
  unfold IsUnimodular denomD
  omega

/-- A pattern is primitive iff it has positive length and is not invariant under any
nontrivial cyclic rotation. -/
def IsPrimitivePattern (ks : List ℕ) : Prop :=
  0 < ks.length ∧ ∀ d < ks.length, 0 < d → ks.rotate d ≠ ks

instance (ks : List ℕ) : Decidable (IsPrimitivePattern ks) := by
  unfold IsPrimitivePattern
  infer_instance

/-- Two patterns are cyclically equivalent iff one is a rotation of the other. -/
def IsCyclicShift (ks₁ ks₂ : List ℕ) : Prop :=
  ∃ r, r < ks₁.length ∧ ks₁.rotate r = ks₂

theorem halvingPatternOf_valid (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (L : ℕ) :
    IsValidPattern (halvingPatternOf pos p L) := by
  intro k hk
  simp only [halvingPatternOf, List.mem_map, List.mem_range] at hk
  rcases hk with ⟨j, _, rfl⟩
  exact stepExpOf_pos pos (isOddPair_stepOf_iterate pos hp j)

/-! ### 4. Cycle-Graph Independent Sets and Lucas Numbers -/

/-- `I ⊆ Fin L` is an independent set of the cycle graph `C_L` (`L ≥ 2`) iff no vertex
`i` and its cyclic successor `(i + 1) % L` both lie in `I`. -/
def IsIndepSetCycle (L : ℕ) (I : Finset (Fin L)) : Prop :=
  ∀ i : Fin L, i ∈ I → ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ∉ I

instance (L : ℕ) (I : Finset (Fin L)) : Decidable (IsIndepSetCycle L I) := by
  unfold IsIndepSetCycle
  infer_instance

/-- The finset `ℐ(C_L)` of all independent sets of the cycle graph `C_L`. -/
def indepSetsCycle (L : ℕ) : Finset (Finset (Fin L)) :=
  Finset.univ.filter (IsIndepSetCycle L)

/-- The ring independent-set power-of-2 sum
`I_L(k) = ∑_{I ∈ ℐ(C_L)} 2^{L - 2|I| + ∑_{j ∈ I} k_j}`. -/
def indepSetSum (L : ℕ) (k : Fin L → ℕ) : ℕ :=
  ∑ I ∈ indepSetsCycle L, 2 ^ (L - 2 * I.card + ∑ j ∈ I, k j)

/-- Lucas numbers: `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) :
    lucas n = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
      have hrec : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
      rw [hrec, ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 2 - 1 = m + 1 := by omega
      have h3 : m + 1 - 1 = m := by omega
      have h4 : m + 3 + 1 = m + 4 := by omega
      have h5 : m + 2 + 1 = m + 3 := by omega
      have h6 : m + 1 + 1 = m + 2 := by omega
      rw [h1, h2, h3, h4, h5, h6]
      have hf4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      omega

theorem two_mul_card_le_of_isIndepSetCycle {L : ℕ} (hL : 2 ≤ L) {I : Finset (Fin L)}
    (hI : IsIndepSetCycle L I) : 2 * I.card ≤ L := by
  let succFin : Fin L → Fin L := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective succFin := by
    intro a b hab
    have hval : (a.val + 1) % L = (b.val + 1) % L := congrArg Fin.val hab
    ext
    by_cases ha : a.val + 1 < L <;> by_cases hb : b.val + 1 < L
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hb' : b.val + 1 = L := by omega
      rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval; omega
    · have ha' : a.val + 1 = L := by omega
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
    · omega
  have hsub : I.image succFin ⊆ Iᶜ := by
    intro x hx
    simp only [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [Finset.mem_compl]
    exact hI i hi
  have hcard1 : (I.image succFin).card = I.card := Finset.card_image_of_injective I hinj
  have hcard2 : (I.image succFin).card ≤ Iᶜ.card := Finset.card_le_card hsub
  have hcompl : I.card + Iᶜ.card = L := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

/-! ### 5. Open Conjectures (Conjecture 6 — Stated Cleanly, Unassumed) -/

/-- **Conjecture 6(1):** For every even integer `L ≥ 12`, the map `T_{+1}` has a primitive
cycle of exact length `L`. -/
def C04EvenLoopsConjecture : Prop :=
  ∀ L : ℕ, Even L → 12 ≤ L → ∃ a b : ℕ, IsPrimitiveCycle L (a, b)

/-- **Combinatorial sufficient form of Conjecture 6(1):** For every even integer `L ≥ 12`,
there exists a primitive valid unimodular pattern `ks` of length `L`
(`I_L(ks) = 2^{S(ks)}`). -/
def C04CombinatorialConjecture : Prop :=
  ∀ L : ℕ, Even L → 12 ≤ L →
    ∃ ks : List ℕ, ks.length = L ∧ IsValidPattern ks ∧ IsPrimitivePattern ks ∧ IsUnimodular ks

/-- **Conjecture 6(2):** Every orbit of `T_{+1}` starting from positive odd integers is
eventually periodic. -/
def C04OrbitBoundednessConjecture : Prop :=
  ∀ a b : ℕ, IsOddPair (a, b) →
    ∃ n L : ℕ, 0 < L ∧ step^[n + L] (a, b) = step^[n] (a, b)

end C04EvenLoops
