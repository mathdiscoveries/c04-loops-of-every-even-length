/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Function.Iterate

/-!
# Palomar Challenge: Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz Map (138 Compared Theorems)

Self-contained Lean 4 + Mathlib specification of the second-order Collatz maps
`T_{+1}(a, b) = (b, oddPart (2*b + a + 1))` and `T_{-1}(a, b) = (b, oddPart (2*b + a - 1))`
on positive odd pairs, the ring independent-set trace formula `tr(Q) = I_L(k)` and unimodular
cycle criterion (Theorem 1), the global sign law `D > 0` / `2^S > 3^L` for `T_{+1}` and `D < 0`
for `T_{-1}`, per-length finiteness for `T_{+1}`, and the explicit unimodular exponent cap
`S ≤ L + L_L - 1` (Theorem 2), the infinite family of primitive 5-cycles (`D = -121`) for `T_{-1}`
(Proposition 3), the smallest unimodular 12-cycle `(768247, 3121313)`, its 322-term sum `2^20`,
its reversal twin `(1102001, 4297121)`, and complete pure-kernel unimodular classification for
even `L ≤ 12` (Proposition 4), and 333 pairwise orbit-disjoint primitive unimodular cycles
covering every even `L ∈ {12, 14, ..., 36}` including the `L = 36` cycle from
`(1460685166063904419, 2328020849736368435)` (Proposition 5). Conjecture 6 remains open.
-/

@[expose] public section

namespace C04EvenLoopsChallenge

open scoped BigOperators

/-! ### Core definitions -/

def v2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if m = 0 then 0
    else if m % 2 = 0 then 1 + v2Aux fuel (m / 2)
    else 0

def v2 (m : ℕ) : ℕ :=
  v2Aux m m

def oddPart (m : ℕ) : ℕ :=
  m / 2 ^ v2 m

def IsOddPair (p : ℕ × ℕ) : Prop :=
  p.1 % 2 = 1 ∧ p.2 % 2 = 1

def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, oddPart (2 * p.2 + p.1 + 1))

def mirrorStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.2, oddPart (2 * p.2 + p.1 - 1))

def stepOf (pos : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if pos then step p else mirrorStep p

def signInt (pos : Bool) : ℤ :=
  if pos then 1 else -1

def stepNumOf (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  if pos then 2 * p.2 + p.1 + 1 else 2 * p.2 + p.1 - 1

def stepExpOf (pos : Bool) (p : ℕ × ℕ) : ℕ :=
  v2 (stepNumOf pos p)

def halvingPatternOf (pos : Bool) (p : ℕ × ℕ) (L : ℕ) : List ℕ :=
  (List.range L).map fun j => stepExpOf pos ((stepOf pos)^[j] p)

def IsCycleOf (pos : Bool) (L : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < L ∧ IsOddPair p ∧ (stepOf pos)^[L] p = p

def IsPrimitiveCycleOf (pos : Bool) (L : ℕ) (p : ℕ × ℕ) : Prop :=
  IsCycleOf pos L p ∧ ∀ d, 0 < d → d < L → (stepOf pos)^[d] p ≠ p

abbrev IsCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsCycleOf true L p

abbrev IsPrimitiveCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsPrimitiveCycleOf true L p

abbrev IsMirrorCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsCycleOf false L p

abbrev IsPrimitiveMirrorCycle (L : ℕ) (p : ℕ × ℕ) : Prop := IsPrimitiveCycleOf false L p

def SameOrbit (p₁ p₂ : ℕ × ℕ) : Prop :=
  ∃ r : ℕ, step^[r] p₁ = p₂

def matN (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, (2 : ℤ) ^ k; 1, 2]

def matQ : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | k :: ks => matQ ks * matN k

def denomD (ks : List ℕ) : ℤ :=
  (2 : ℤ) ^ ks.sum - (matQ ks).trace + (-1 : ℤ) ^ ks.length

def IsValidPattern (ks : List ℕ) : Prop :=
  ∀ k ∈ ks, 1 ≤ k

def IsUnimodular (ks : List ℕ) : Prop :=
  (matQ ks).trace = (2 : ℤ) ^ ks.sum

abbrev IsPrimitivePattern (ks : List ℕ) : Prop :=
  0 < ks.length ∧ ∀ d < ks.length, 0 < d → ks.rotate d ≠ ks

def IsCyclicShift (ks₁ ks₂ : List ℕ) : Prop :=
  ∃ r, r < ks₁.length ∧ ks₁.rotate r = ks₂

abbrev IsIndepSetCycle (L : ℕ) (I : Finset (Fin L)) : Prop :=
  ∀ i : Fin L, i ∈ I →
    ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ ∉ I

def indepSetsCycle (L : ℕ) : Finset (Finset (Fin L)) :=
  Finset.univ.filter (IsIndepSetCycle L)

def indepSetSum (L : ℕ) (k : Fin L → ℕ) : ℕ :=
  ∑ I ∈ indepSetsCycle L, 2 ^ (L - 2 * I.card + ∑ j ∈ I, k j)

abbrev IsIndepSetPath (m : ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ i : Fin m, (h : i.val + 1 < m) → i ∈ I → ⟨i.val + 1, h⟩ ∉ I

def indepSetsPath (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (IsIndepSetPath m)

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def matNQ (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, (2 : ℚ) ^ k; 1, 2]

def matQQ : List ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | [] => 1
  | k :: ks => matQQ ks * matNQ k

def matP (ks : List ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  ((2 : ℚ) ^ ks.sum)⁻¹ • matQQ ks

def forwardStepQ (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  ((2 : ℚ) ^ k)⁻¹ • (matNQ k).mulVec v + (c / (2 : ℚ) ^ k) • ![0, 1]

def forwardWalkQ : List ℕ → ℚ → (Fin 2 → ℚ) → (Fin 2 → ℚ)
  | [], _, v => v
  | k :: ks, c, v => forwardWalkQ ks c (forwardStepQ k c v)

def transVecQ : List ℕ → Fin 2 → ℚ
  | [] => 0
  | k :: ks => (matP ks).mulVec (((2 : ℚ) ^ k)⁻¹ • ![0, 1]) + transVecQ ks

def matM (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-2, (2 : ℤ) ^ k; 1, 0]

def matMProd : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | k :: ks => matM k * matMProd ks

def backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![(2 : ℤ) ^ k * v 1 - 2 * v 0 - c, v 0]

def backwardWalkZ : List ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ)
  | [], _, v => v
  | k :: ks, c, v => backwardStepZ k c (backwardWalkZ ks c v)

def backwardTransZ : List ℕ → ℤ → Fin 2 → ℤ
  | [], _ => 0
  | k :: ks, c => (matM k).mulVec (backwardTransZ ks c) - c • ![1, 0]

def mirrorParam (K : ℕ) : ℕ :=
  (2 ^ (K + 1) + 7) / 11

def kSmall54 : List ℕ :=
  [2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 1, 3, 1, 1,
   1, 1, 1, 4, 1, 3, 4, 1, 1, 1, 2, 1, 1, 3, 1, 1, 3, 6, 3, 1, 2, 2, 1, 1, 2, 5, 1]

def kSmall29 : List ℕ :=
  [1, 1, 1, 4, 3, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 1, 4, 5, 1]

def k12 : List ℕ :=
  [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]

def k12Rev : List ℕ :=
  [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1]

def k12Fn : Fin 12 → ℕ :=
  fun j => k12.getD j.val 0

def terms12 : List ℕ :=
  [768247, 3121313, 3505437, 2533047, 2142883, 3409407,
   4480849, 6185553, 4212989, 3652883, 2879689, 4706131]

def k36 : List ℕ :=
  [1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 2,
   1, 1, 1, 2, 2, 1, 1, 2, 3, 2, 1, 3, 1, 4, 3, 2, 2, 1]

structure LoopWitness where
  len : ℕ
  sum : ℕ
  a : ℕ
  b : ℕ
  ks : List ℕ

def IsVerifiedUnimodularLoop (w : LoopWitness) : Prop :=
  Even w.len ∧ 12 ≤ w.len ∧ w.len ≤ 36 ∧
    w.ks.length = w.len ∧ w.ks.sum = w.sum ∧
    IsPrimitiveCycle w.len (w.a, w.b) ∧
    halvingPatternOf true (w.a, w.b) w.len = w.ks ∧
    IsUnimodular w.ks ∧ denomD w.ks = 1 ∧
    3 ^ w.len < 2 ^ w.sum ∧
    (∀ j < w.len, w.a ≤ (step^[j] (w.a, w.b)).1)

def C04EvenLoopsConjecture : Prop :=
  ∀ L : ℕ, Even L → 12 ≤ L → ∃ a b : ℕ, IsPrimitiveCycle L (a, b)

def C04CombinatorialConjecture : Prop :=
  ∀ L : ℕ, Even L → 12 ≤ L →
    ∃ ks : List ℕ, ks.length = L ∧ IsValidPattern ks ∧ IsPrimitivePattern ks ∧ IsUnimodular ks

def C04OrbitBoundednessConjecture : Prop :=
  ∀ a b : ℕ, IsOddPair (a, b) →
    ∃ n L : ℕ, 0 < L ∧ step^[n + L] (a, b) = step^[n] (a, b)

/-! ### 1. Core 2-adic valuation, dynamics, transfer matrices, and Lucas lemmas (31 theorems) -/

theorem v2_zero : v2 0 = 0 := by sorry

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by sorry

theorem v2_two_mul {m : ℕ} (hm : m ≠ 0) : v2 (2 * m) = 1 + v2 m := by sorry

theorem v2_two_pow_mul {k q : ℕ} (hq : q % 2 = 1) : v2 (2 ^ k * q) = k := by sorry

theorem two_pow_v2_dvd (m : ℕ) : 2 ^ v2 m ∣ m := by sorry

theorem two_pow_v2_mul_oddPart (m : ℕ) : 2 ^ v2 m * oddPart m = m := by sorry

theorem oddPart_mod_two {m : ℕ} (hm : m ≠ 0) : oddPart m % 2 = 1 := by sorry

theorem oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by sorry

theorem v2_and_oddPart_eq_of_mul_odd {m k q : ℕ} (heq : m = 2 ^ k * q) (hq : q % 2 = 1) :
    v2 m = k ∧ oddPart m = q := by sorry

theorem v2_pos_of_even {m : ℕ} (hm : m ≠ 0) (hev : m % 2 = 0) : 1 ≤ v2 m := by sorry

theorem stepNumOf_pos_and_even (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    2 ≤ stepNumOf pos p ∧ stepNumOf pos p % 2 = 0 := by sorry

theorem stepNumOf_cast_int (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    (stepNumOf pos p : ℤ) = 2 * (p.2 : ℤ) + (p.1 : ℤ) + signInt pos := by sorry

theorem stepExpOf_pos (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    1 ≤ stepExpOf pos p := by sorry

theorem isOddPair_stepOf (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    IsOddPair (stepOf pos p) := by sorry

theorem isOddPair_stepOf_iterate (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    IsOddPair ((stepOf pos)^[n] p) := by sorry

theorem stepOf_eq_pair (pos : Bool) (p : ℕ × ℕ) :
    stepOf pos p = (p.2, oddPart (stepNumOf pos p)) := by sorry

theorem two_pow_stepExpOf_mul_next (pos : Bool) (p : ℕ × ℕ) :
    2 ^ stepExpOf pos p * (stepOf pos p).2 = stepNumOf pos p := by sorry

theorem stepOf_and_exp_of_eq (pos : Bool) {p : ℕ × ℕ} {k q : ℕ}
    (heq : stepNumOf pos p = 2 ^ k * q) (hq : q % 2 = 1) :
    stepExpOf pos p = k ∧ stepOf pos p = (p.2, q) := by sorry

theorem halvingPatternOf_length (pos : Bool) (p : ℕ × ℕ) (L : ℕ) :
    (halvingPatternOf pos p L).length = L := by sorry

theorem halvingPatternOf_getElem (pos : Bool) (p : ℕ × ℕ) (L j : ℕ) (hj : j < L) :
    (halvingPatternOf pos p L)[j]? = some (stepExpOf pos ((stepOf pos)^[j] p)) := by sorry

theorem halvingPatternOf_valid (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (L : ℕ) :
    IsValidPattern (halvingPatternOf pos p L) := by sorry

theorem matQ_nil : matQ [] = 1 := by sorry

theorem matQ_cons (k : ℕ) (ks : List ℕ) : matQ (k :: ks) = matQ ks * matN k := by sorry

theorem matQ_append (ks₁ ks₂ : List ℕ) : matQ (ks₁ ++ ks₂) = matQ ks₂ * matQ ks₁ := by sorry

theorem matQ_singleton (k : ℕ) : matQ [k] = matN k := by sorry

theorem matQ_concat (ks : List ℕ) (k : ℕ) : matQ (ks ++ [k]) = matN k * matQ ks := by sorry

theorem det_matN (k : ℕ) : (matN k).det = -((2 : ℤ) ^ k) := by sorry

theorem det_matQ (ks : List ℕ) :
    (matQ ks).det = (-1 : ℤ) ^ ks.length * (2 : ℤ) ^ ks.sum := by sorry

theorem isUnimodular_iff_denomD (ks : List ℕ) :
    IsUnimodular ks ↔ denomD ks = (-1 : ℤ) ^ ks.length := by sorry

theorem lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) :
    lucas n = Nat.fib (n + 1) + Nat.fib (n - 1) := by sorry

theorem two_mul_card_le_of_isIndepSetCycle {L : ℕ} (hL : 2 ≤ L) {I : Finset (Fin L)}
    (hI : IsIndepSetCycle L I) : 2 * I.card ≤ L := by sorry

/-! ### 2. Theorem 1: Trace formula, symmetries, affine equations, and unimodular criterion (48 theorems) -/

theorem trace_matQ_eq_indepSetSum {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) := by sorry

theorem two_pow_div_indepSetSum {L : ℕ} (hL : 2 ≤ L) {k : Fin L → ℕ} (hk : ∀ j, 1 ≤ k j) :
    2 ^ ((L + 1) / 2) ∣ indepSetSum L k := by sorry

theorem two_pow_div_trace_matQ {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace := by sorry

theorem length_le_sum_of_valid {ks : List ℕ} (hk : IsValidPattern ks) :
    ks.length ≤ ks.sum := by sorry

theorem denomD_mod_two_pow {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length := by sorry

theorem trace_matQ_rotate (ks : List ℕ) (r : ℕ) :
    (matQ (ks.rotate r)).trace = (matQ ks).trace := by sorry

theorem denomD_rotate (ks : List ℕ) (r : ℕ) :
    denomD (ks.rotate r) = denomD ks := by sorry

theorem isUnimodular_rotate (ks : List ℕ) (r : ℕ) :
    IsUnimodular (ks.rotate r) ↔ IsUnimodular ks := by sorry

theorem indepSetSum_reverse {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k := by sorry

theorem trace_matQ_reverse (ks : List ℕ) :
    (matQ ks.reverse).trace = (matQ ks).trace := by sorry

theorem denomD_reverse (ks : List ℕ) :
    denomD ks.reverse = denomD ks := by sorry

theorem isUnimodular_reverse (ks : List ℕ) :
    IsUnimodular ks.reverse ↔ IsUnimodular ks := by sorry

theorem matN_four_swap {j k : ℕ} (hk : 2 ≤ k) :
    matN k * matN 3 * matN 1 * matN j =
      matN (k - 1) * matN 1 * matN 3 * matN (j + 1) := by sorry

theorem card_indepSetsPath (m : ℕ) :
    (indepSetsPath m).card = Nat.fib (m + 2) := by sorry

theorem card_indepSetsCycle_eq_lucas {L : ℕ} (hL : 2 ≤ L) :
    (indepSetsCycle L).card = lucas L := by sorry

theorem matQQ_eq_map_int (ks : List ℕ) :
    matQQ ks = (matQ ks).map (Int.cast : ℤ → ℚ) := by sorry

theorem trace_matQQ (ks : List ℕ) :
    (matQQ ks).trace = ((matQ ks).trace : ℚ) := by sorry

theorem det_matQQ (ks : List ℕ) :
    (matQQ ks).det = (-1 : ℚ) ^ ks.length * (2 : ℚ) ^ ks.sum := by sorry

theorem matP_nil : matP [] = 1 := by sorry

theorem matP_cons (k : ℕ) (ks : List ℕ) :
    matP (k :: ks) = matP ks * (((2 : ℚ) ^ k)⁻¹ • matNQ k) := by sorry

theorem trace_matP (ks : List ℕ) :
    (matP ks).trace = ((matQ ks).trace : ℚ) / (2 : ℚ) ^ ks.sum := by sorry

theorem det_matP (ks : List ℕ) :
    (matP ks).det = (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum := by sorry

theorem det_one_sub_matP (ks : List ℕ) :
    (1 - matP ks).det = (denomD ks : ℚ) / (2 : ℚ) ^ ks.sum := by sorry

theorem forwardStepQ_apply (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardStepQ k c v = ![v 1, (2 * v 1 + v 0 + c) / (2 : ℚ) ^ k] := by sorry

theorem forwardWalkQ_eq_affine (ks : List ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardWalkQ ks c v = (matP ks).mulVec v + c • transVecQ ks := by sorry

theorem matQQ_nonneg (ks : List ℕ) (i j : Fin 2) : 0 ≤ matQQ ks i j := by sorry

theorem matQQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matQQ ks i j := by sorry

theorem matP_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matP ks i j := by sorry

theorem transVecQ_nonneg (ks : List ℕ) (i : Fin 2) : 0 ≤ transVecQ ks i := by sorry

theorem transVecQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i : Fin 2) :
    0 < transVecQ ks i := by sorry

theorem backwardStepZ_eq_affine (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardStepZ k c v = (matM k).mulVec v - c • ![1, 0] := by sorry

theorem backwardWalkZ_eq_affine (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardWalkZ ks c v = (matMProd ks).mulVec v + backwardTransZ ks c := by sorry

theorem forwardStepQ_backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardStepQ k (c : ℚ) (fun i => (backwardStepZ k c v i : ℚ)) = fun i => (v i : ℚ) := by sorry

theorem forwardWalkQ_backwardWalkZ (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardWalkQ ks (c : ℚ) (fun i => (backwardWalkZ ks c v i : ℚ)) = fun i => (v i : ℚ) := by sorry

theorem matM_mul_matP_single (k : ℕ) :
    (matM k).map (Int.cast : ℤ → ℚ) * (((2 : ℚ) ^ k)⁻¹ • matNQ k) = 1 := by sorry

theorem matMProd_mul_matP (ks : List ℕ) :
    (matMProd ks).map (Int.cast : ℤ → ℚ) * matP ks = 1 := by sorry

theorem det_one_sub_matMProd_of_unimodular {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matMProd ks).det = 1 := by sorry

theorem one_sub_matP_mul_cayley_inv {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matP ks) * (((-1 : ℚ) ^ ks.length) • matQQ ks) = 1 := by sorry

theorem stepOf_iterate_eq_forwardWalkQ (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    (fun i : Fin 2 =>
      if i = 0 then (((stepOf pos)^[n] p).1 : ℚ) else (((stepOf pos)^[n] p).2 : ℚ)) =
      forwardWalkQ (halvingPatternOf pos p n) (signInt pos : ℚ)
        (fun i : Fin 2 => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) := by sorry

theorem cycle_fixed_point_forwardWalkQ (pos : Bool) {L : ℕ} {p : ℕ × ℕ}
    (hcyc : IsCycleOf pos L p) :
    let v : Fin 2 → ℚ := fun i => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)
    (1 - matP (halvingPatternOf pos p L)).mulVec v =
      (signInt pos : ℚ) • transVecQ (halvingPatternOf pos p L) := by sorry

theorem cycle_unique_of_denomD_ne_zero (pos : Bool) {L : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : IsCycleOf pos L p₁) (h₂ : IsCycleOf pos L p₂)
    (hpat : halvingPatternOf pos p₁ L = halvingPatternOf pos p₂ L)
    (hD : denomD (halvingPatternOf pos p₁ L) ≠ 0) : p₁ = p₂ := by sorry

theorem backwardWalkZ_odd (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks)
    (u : Fin 2 → ℤ) (hu : ∀ i, u i % 2 = 1) :
    ∀ i, backwardWalkZ ks (signInt pos) u i % 2 = 1 := by sorry

theorem unimodular_criterion_even {ks : List ℕ} (hL : 2 ≤ ks.length) (hev : Even ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks := by sorry

theorem unimodular_criterion_odd {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ,
      IsPrimitiveMirrorCycle ks.length p ∧ halvingPatternOf false p ks.length = ks := by sorry

theorem unimodular_odd_neg_rat_fixed_point {ks : List ℕ} (hL : 3 ≤ ks.length)
    (hodd : Odd ks.length) (huni : IsUnimodular ks) {v : Fin 2 → ℚ}
    (hfix : forwardWalkQ ks 1 v = v) :
    v 0 < 0 ∧ v 1 < 0 := by sorry

theorem unimodular_odd_no_pos_cycle {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (huni : IsUnimodular ks) {p : ℕ × ℕ} (hcyc : IsCycle ks.length p) :
    halvingPatternOf true p ks.length ≠ ks := by sorry

theorem combinatorial_implies_even_loops :
    C04CombinatorialConjecture → C04EvenLoopsConjecture := by sorry

theorem even_loops_implies_infinite_cycles :
    C04EvenLoopsConjecture → {p : ℕ × ℕ | ∃ L, IsPrimitiveCycle L p}.Infinite := by sorry

/-! ### 3. Theorem 2: Sign law, Jensen floor, finiteness, carry lemma, unimodular cap (10 theorems) -/

theorem cycle_len_one_pos {p : ℕ × ℕ} (hcyc : IsCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf true p 1 = [2] := by sorry

theorem cycle_len_one_neg {p : ℕ × ℕ} (hcyc : IsMirrorCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf false p 1 = [1] := by sorry

theorem sign_law_pos {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    0 < denomD (halvingPatternOf true p L) := by sorry

theorem sign_law_neg {L : ℕ} {p : ℕ × ℕ} (hcyc : IsMirrorCycle L p) :
    denomD (halvingPatternOf false p L) < 0 := by sorry

theorem two_pow_sum_gt_three_pow {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    3 ^ L < 2 ^ (halvingPatternOf true p L).sum := by sorry

theorem finite_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsCycle L p}.Finite := by sorry

theorem finite_primitive_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsPrimitiveCycle L p}.Finite := by sorry

theorem carry_lemma_nat (n : ℕ) (l : List ℕ) (M : ℕ)
    (hlen : l.length = n) (hn : 1 ≤ n) (hsum : (l.map (fun x => 2 ^ x)).sum = 2 ^ M)
    (a : ℕ) (ha : a ∈ l) : M ≤ a + n - 1 := by sorry

theorem carry_lemma_int {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℤ)
    (hsum : ∑ r : Fin N, (2 : ℚ) ^ (e r) = 1) (r : Fin N) :
    -((N : ℤ) - 1) ≤ e r := by sorry

theorem unimodular_sum_le {ks : List ℕ} (hL : 2 ≤ ks.length) (huni : IsUnimodular ks) :
    ks.sum ≤ ks.length + lucas ks.length - 1 := by sorry

/-! ### 4. Proposition 3: Infinite 5-cycle family for the mirror map `T_{-1}` (9 theorems) -/

theorem eleven_dvd_two_pow_add_seven {K : ℕ} (hK : K % 10 = 1) :
    11 ∣ 2 ^ (K + 1) + 7 := by sorry

theorem eleven_mul_mirrorParam {K : ℕ} (hK : K % 10 = 1) :
    11 * mirrorParam K = 2 ^ (K + 1) + 7 := by sorry

theorem mirrorParam_mod_eight {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    mirrorParam K % 8 = 5 := by sorry

theorem mirrorParam_ge_five {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    5 ≤ mirrorParam K := by sorry

theorem matQ_mirror_five (K : ℕ) :
    matQ [1, 1, 1, 1, K] = !![16 * (2 : ℤ) ^ K, 44 * (2 : ℤ) ^ K; 44, 120] := by sorry

theorem trace_matQ_mirror_five (K : ℕ) :
    (matQ [1, 1, 1, 1, K]).trace = (2 : ℤ) ^ (K + 4) + 120 := by sorry

theorem denomD_mirror_five (K : ℕ) :
    denomD [1, 1, 1, 1, K] = -121 := by sorry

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
      mirrorStep^[5] p0 = p0 := by sorry

theorem mirror_infinite_five_cycles :
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by sorry

/-! ### 5. Small loops, worked examples, 12-cycle witness, and controls (13 theorems) -/

theorem small_loop_1 :
    IsPrimitiveCycle 1 (1, 1) ∧
      halvingPatternOf true (1, 1) 1 = [2] ∧
      ([2] : List ℕ).sum = 2 ∧
      denomD [2] = 1 := by sorry

theorem small_loop_2 :
    IsPrimitiveCycle 2 (1, 3) ∧
      halvingPatternOf true (1, 3) 2 = [3, 1] ∧
      ([3, 1] : List ℕ).sum = 4 ∧
      denomD [3, 1] = 3 := by sorry

theorem small_loop_54 :
    IsPrimitiveCycle 54 (109, 615) ∧
      halvingPatternOf true (109, 615) 54 = kSmall54 ∧
      kSmall54.sum = 91 ∧
      denomD kSmall54 = 16638719030521076910129153 ∧
      (∀ j < 54, 109 ≤ (step^[j] (109, 615)).1) := by sorry

theorem small_loop_29 :
    IsPrimitiveCycle 29 (2199, 6667) ∧
      halvingPatternOf true (2199, 6667) 29 = kSmall29 ∧
      kSmall29.sum = 48 ∧
      denomD kSmall29 = 245020229631 ∧
      (∀ j < 29, 2199 ≤ (step^[j] (2199, 6667)).1) := by sorry

theorem worked_example_3_5 :
    step^[5] (3, 5) = (3, 1) ∧
      step^[6] (3, 5) = (1, 3) ∧
      step^[8] (3, 5) = (1, 3) ∧
      halvingPatternOf true (3, 5) 8 = [1, 2, 1, 3, 4, 1, 3, 1] := by sorry

theorem length2_rational_examples :
    forwardWalkQ [1, 4] 1 ![17 / 11, 3 / 11] = ![17 / 11, 3 / 11] ∧
      forwardWalkQ [1, 2] 1 ![-5, -3] = ![-5, -3] := by sorry

theorem smallest_12_cycle :
    IsPrimitiveCycle 12 (768247, 3121313) ∧
      halvingPatternOf true (768247, 3121313) 12 = k12 ∧
      k12.sum = 20 ∧
      (matQ k12).trace = 1048576 ∧
      IsUnimodular k12 ∧
      denomD k12 = 1 ∧
      (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1) := by sorry

theorem smallest_12_cycle_table :
    ∀ j : Fin 12, (step^[j.val] (768247, 3121313)).1 = terms12.getD j.val 0 := by sorry

theorem smallest_12_cycle_linear_closure :
    forwardWalkQ k12 1 ![768247, 3121313] = ![768247, 3121313] ∧
      (44800 * (768247 : ℤ) + 118016 * 3121313 + 342528 = 2 ^ 19 * 768247) ∧
      (364032 * (768247 : ℤ) + 958976 * 3121313 + 3152896 = 2 ^ 20 * 3121313) := by sorry

theorem reversal_twin_12_cycle :
    IsPrimitiveCycle 12 (1102001, 4297121) ∧
      halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧
      k12Rev.sum = 20 ∧
      IsUnimodular k12Rev ∧
      denomD k12Rev = 1 ∧
      IsCyclicShift k12.reverse k12Rev ∧
      ¬ IsCyclicShift k12 k12Rev ∧
      (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) := by sorry

theorem indepSet_12_exact_sum :
    (indepSetsCycle 12).card = 322 ∧
      lucas 12 = 322 ∧
      indepSetSum 12 k12Fn = 2 ^ 20 ∧
      6 * 2 ^ 8 + 47 * 2 ^ 9 + 97 * 2 ^ 10 + 71 * 2 ^ 11 +
        42 * 2 ^ 12 + 44 * 2 ^ 13 + 15 * 2 ^ 14 = 2 ^ 20 := by sorry

theorem k12_exponent_mutations_break_D1 :
    (∀ i : Fin 12, denomD (k12.set i.val (k12.getD i.val 0 + 1)) ≠ 1) ∧
    (∀ i : Fin 12, 1 < k12.getD i.val 0 → denomD (k12.set i.val (k12.getD i.val 0 - 1)) ≠ 1) ∧
    ((List.finRange 12).countP (fun i => 1 < k12.getD i.val 0) = 6) := by sorry

theorem k12_neighbor_perturbations_collapse :
    step^[63] (768245, 3121313) = (1, 1) ∧
      step^[225] (768249, 3121313) = (1, 3) ∧
      step^[165] (768247, 3121311) = (1, 3) ∧
      step^[151] (768247, 3121315) = (1, 1) := by sorry

/-! ### 6. Proposition 4: Monotonicity pruning and complete unimodular census for even `L ≤ 12` (11 theorems) -/

theorem indepSetSum_mono {L : ℕ} (hL : 2 ≤ L) {k₁ k₂ : Fin L → ℕ}
    (hle : ∀ j, k₁ j ≤ k₂ j) :
    indepSetSum L k₂ * 2 ^ (∑ j : Fin L, k₁ j) ≤
      indepSetSum L k₁ * 2 ^ (∑ j : Fin L, k₂ j) := by sorry

theorem unimodular_trace_lower_bound {ks₁ ks₂ : List ℕ}
    (hL : 2 ≤ ks₁.length) (hlen : ks₁.length = ks₂.length)
    (hle : ∀ i < ks₁.length, ks₁.getD i 0 ≤ ks₂.getD i 0)
    (huni : IsUnimodular ks₂) :
    ((2 : ℤ) ^ ks₁.sum) ≤ (matQ ks₁).trace := by sorry

theorem exists_rotate_last_max {ks : List ℕ} (hne : ks ≠ []) :
    ∃ r < ks.length, ∃ pre : List ℕ, ∃ kLast : ℕ,
      ks.rotate r = pre ++ [kLast] ∧ ∀ x ∈ pre, x ≤ kLast := by sorry

theorem no_unimodular_L2 {ks : List ℕ} (hlen : ks.length = 2) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem no_unimodular_L4 {ks : List ℕ} (hlen : ks.length = 4) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem no_unimodular_L6 {ks : List ℕ} (hlen : ks.length = 6) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem no_unimodular_L8 {ks : List ℕ} (hlen : ks.length = 8) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem no_unimodular_L10 {ks : List ℕ} (hlen : ks.length = 10) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem no_unimodular_even_le_10 {L : ℕ} (hev : Even L) (hL2 : 2 ≤ L) (hL10 : L ≤ 10)
    {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by sorry

theorem unimodular_L12_classification {ks : List ℕ} (hlen : ks.length = 12)
    (hval : IsValidPattern ks) (huni : IsUnimodular ks) :
    IsCyclicShift ks k12 ∨ IsCyclicShift ks k12Rev := by sorry

theorem unimodular_cycles_L12_exact {p : ℕ × ℕ} (hcyc : IsCycle 12 p)
    (huni : IsUnimodular (halvingPatternOf true p 12)) :
    (∃ r < 12, step^[r] p = (768247, 3121313)) ∨
      (∃ r < 12, step^[r] p = (1102001, 4297121)) := by sorry

/-! ### 7. Proposition 5: Orbit disjointness, all 333 verified cycles (`L = 12..36`), and `L = 36` witness (6 theorems) -/

theorem step_iterate_mod_of_cycle {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) (n : ℕ) :
    step^[n % L] p = step^[n] p := by sorry

theorem orbits_disjoint_of_ne_min_or_len {L₁ L₂ : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h1 : IsPrimitiveCycle L₁ p₁) (hm1 : ∀ j < L₁, p₁.1 ≤ (step^[j] p₁).1)
    (h2 : IsPrimitiveCycle L₂ p₂) (hm2 : ∀ j < L₂, p₂.1 ≤ (step^[j] p₂).1)
    (hne : L₁ ≠ L₂ ∨ p₁.1 ≠ p₂.1) : ¬ SameOrbit p₁ p₂ := by sorry

theorem exists_primitive_unimodular_cycle_even_12_to_36 {L : ℕ}
    (hev : Even L) (h12 : 12 ≤ L) (h36 : L ≤ 36) :
    ∃ a b : ℕ, ∃ ks : List ℕ,
      ks.length = L ∧
      IsPrimitiveCycle L (a, b) ∧
      halvingPatternOf true (a, b) L = ks ∧
      IsUnimodular ks ∧
      denomD ks = 1 := by sorry

theorem headline_L36_cycle :
    IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧
      halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧
      k36.sum = 59 ∧
      IsUnimodular k36 ∧
      denomD k36 = 1 ∧
      3 ^ 36 < 2 ^ 59 ∧
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1) := by sorry

theorem length2_small_patterns_classification {k₁ k₂ : ℕ}
    (h1lo : 1 ≤ k₁) (h1hi : k₁ ≤ 4) (h2lo : 1 ≤ k₂) (h2hi : k₂ ≤ 4) :
    (∃ p : ℕ × ℕ, IsCycle 2 p ∧ halvingPatternOf true p 2 = [k₁, k₂]) ↔
      (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 2 ∧ k₂ = 2) ∨ (k₁ = 3 ∧ k₂ = 1) := by sorry

theorem exists_333_pairwise_disjoint_unimodular_cycles :
    ∃ ws : List LoopWitness,
      ws.length = 333 ∧
      (∀ w ∈ ws, IsVerifiedUnimodularLoop w) ∧
      ws.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b)) ∧
      ([12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36].map
        (fun L => (ws.filter (fun w => w.len == L)).length) =
        [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]) ∧
      (∀ L minA,
        (L, minA) ∈ [(12, 768247), (14, 7051559), (16, 73102551), (18, 729551789),
          (20, 7177273775), (22, 62398364703), (24, 918725920319), (26, 10991570958047),
          (28, 148176299432591), (30, 2042530046742771), (32, 8934629109185893),
          (34, 57655742904218627), (36, 1460685166063904419)] →
        (∃ w ∈ ws, w.len = L ∧ w.a = minA) ∧ (∀ w ∈ ws, w.len = L → minA ≤ w.a)) ∧
      (∀ L ∈ ([12, 14, 16, 18, 20, 22] : List ℕ),
        ∀ w ∈ ws, w.len = L → ∃ u ∈ ws, u.len = L ∧ IsCyclicShift w.ks.reverse u.ks) := by sorry

/-! ### 8. Sanity witnesses & unified paper theorem bundles (10 theorems) -/

theorem sanity_oddPart_24 : oddPart 24 = 3 := by sorry

theorem sanity_step_3_5 : step (3, 5) = (5, 7) := by sorry

theorem sanity_lucas_12 : lucas 12 = 322 := by sorry

theorem sanity_denomD_k12 : denomD k12 = 1 := by sorry

theorem main_four_small_loops :
    IsPrimitiveCycle 1 (1, 1) ∧
      IsPrimitiveCycle 2 (1, 3) ∧
      IsPrimitiveCycle 54 (109, 615) ∧
      IsPrimitiveCycle 29 (2199, 6667) := by sorry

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
        (∀ {p : ℕ × ℕ}, IsCycle ks.length p → halvingPatternOf true p ks.length ≠ ks))) := by sorry

theorem paper_thm2_finiteness :
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsCycle L p →
      0 < denomD (halvingPatternOf true p L) ∧ 3 ^ L < 2 ^ (halvingPatternOf true p L).sum) ∧
    (∀ {L : ℕ} {p : ℕ × ℕ}, IsMirrorCycle L p →
      denomD (halvingPatternOf false p L) < 0) ∧
    (∀ L : ℕ, 1 ≤ L → {p : ℕ × ℕ | IsCycle L p}.Finite) ∧
    (∀ {ks : List ℕ}, 2 ≤ ks.length → IsUnimodular ks →
      ks.sum ≤ ks.length + lucas ks.length - 1) := by sorry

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
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by sorry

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
      (∃ r < 12, step^[r] p = (1102001, 4297121))) := by sorry

theorem paper_prop5_census_36 :
    (∃ ws : List LoopWitness,
      ws.length = 333 ∧
      (∀ w ∈ ws, IsVerifiedUnimodularLoop w) ∧
      ws.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b)) ∧
      ([12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36].map
        (fun L => (ws.filter (fun w => w.len == L)).length) =
        [2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]) ∧
      (∀ L minA,
        (L, minA) ∈ [(12, 768247), (14, 7051559), (16, 73102551), (18, 729551789),
          (20, 7177273775), (22, 62398364703), (24, 918725920319), (26, 10991570958047),
          (28, 148176299432591), (30, 2042530046742771), (32, 8934629109185893),
          (34, 57655742904218627), (36, 1460685166063904419)] →
        (∃ w ∈ ws, w.len = L ∧ w.a = minA) ∧ (∀ w ∈ ws, w.len = L → minA ≤ w.a)) ∧
      (∀ L ∈ ([12, 14, 16, 18, 20, 22] : List ℕ),
        ∀ w ∈ ws, w.len = L → ∃ u ∈ ws, u.len = L ∧ IsCyclicShift w.ks.reverse u.ks)) ∧
    (∀ {L : ℕ}, Even L → 12 ≤ L → L ≤ 36 →
      ∃ a b : ℕ, ∃ ks : List ℕ,
        ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧
        halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1) ∧
    (IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧
      halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧
      k36.sum = 59 ∧
      IsUnimodular k36 ∧
      denomD k36 = 1 ∧
      3 ^ 36 < 2 ^ 59 ∧
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1)) := by sorry

end C04EvenLoopsChallenge
