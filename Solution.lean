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
public import C04EvenLoops.PaperDraft3

import Mathlib.Tactic

/-!
# Palomar Solution: Even-Length Cycles Through Length 36 and Per-Length Finiteness for a Second-Order Collatz Map (138 Compared Theorems)

Zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4.35 + Mathlib proofs of all 138
compared theorems in `Challenge.lean`, bridging `C04EvenLoopsChallenge` to the full
`C04EvenLoops` library (`Defs`, `Criterion`, `Finiteness`, `MirrorContrast`,
`Witness12AndSmall`, `UnimodularCensus12`, `Census36Data`, `Census36`, `Main`, and `PaperDraft3`).
-/

@[expose] public section

namespace C04EvenLoopsChallenge

open scoped BigOperators

/-! ### Core definitions (identical to `Challenge.lean`) -/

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

/-! ### Private Equivalence Bridge to `C04EvenLoops` -/

private theorem v2Aux_eq : ∀ fuel m : ℕ, m ≤ fuel → v2Aux fuel m = C04EvenLoops.v2 m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    exact C04EvenLoops.v2_zero.symm
  | fuel + 1, m, hm => by
    unfold v2Aux
    by_cases h0 : m = 0
    · subst h0
      simpa using C04EvenLoops.v2_zero.symm
    · by_cases hev : m % 2 = 0
      · simp only [h0, hev, ↓reduceIte]
        have hlt : m / 2 ≤ fuel := by omega
        rw [v2Aux_eq fuel (m / 2) hlt]
        have hm2 : m = 2 * (m / 2) := by omega
        have hdiv0 : m / 2 ≠ 0 := by omega
        conv_rhs => rw [hm2]
        exact (C04EvenLoops.v2_two_mul hdiv0).symm
      · simp only [h0, hev, ↓reduceIte]
        have hodd : m % 2 = 1 := by omega
        exact (C04EvenLoops.v2_of_odd hodd).symm

private theorem v2_eq (m : ℕ) : v2 m = C04EvenLoops.v2 m :=
  v2Aux_eq m m (le_refl m)

private theorem oddPart_eq (m : ℕ) : oddPart m = C04EvenLoops.oddPart m := by
  unfold oddPart C04EvenLoops.oddPart
  rw [v2_eq]

private theorem isOddPair_iff (p : ℕ × ℕ) : IsOddPair p ↔ C04EvenLoops.IsOddPair p := Iff.rfl

private theorem step_eq : step = C04EvenLoops.step := by
  funext p
  simp only [step, C04EvenLoops.step, oddPart_eq]

private theorem mirrorStep_eq : mirrorStep = C04EvenLoops.mirrorStep := by
  funext p
  simp only [mirrorStep, C04EvenLoops.mirrorStep, oddPart_eq]

private theorem stepOf_eq (pos : Bool) : stepOf pos = C04EvenLoops.stepOf pos := by
  funext p
  cases pos <;> simp [stepOf, C04EvenLoops.stepOf, step_eq, mirrorStep_eq]

private theorem signInt_eq (pos : Bool) : signInt pos = C04EvenLoops.signInt pos := by
  cases pos <;> rfl

private theorem stepNumOf_eq (pos : Bool) (p : ℕ × ℕ) :
    stepNumOf pos p = C04EvenLoops.stepNumOf pos p := by
  cases pos <;> rfl

private theorem stepExpOf_eq (pos : Bool) (p : ℕ × ℕ) :
    stepExpOf pos p = C04EvenLoops.stepExpOf pos p := by
  unfold stepExpOf C04EvenLoops.stepExpOf
  rw [v2_eq, stepNumOf_eq]

private theorem halvingPatternOf_eq (pos : Bool) (p : ℕ × ℕ) (L : ℕ) :
    halvingPatternOf pos p L = C04EvenLoops.halvingPatternOf pos p L := by
  unfold halvingPatternOf C04EvenLoops.halvingPatternOf
  congr 1
  funext j
  rw [stepOf_eq, stepExpOf_eq]

private theorem isCycleOf_iff (pos : Bool) (L : ℕ) (p : ℕ × ℕ) :
    IsCycleOf pos L p ↔ C04EvenLoops.IsCycleOf pos L p := by
  unfold IsCycleOf C04EvenLoops.IsCycleOf
  rw [stepOf_eq, isOddPair_iff]

private theorem isPrimitiveCycleOf_iff (pos : Bool) (L : ℕ) (p : ℕ × ℕ) :
    IsPrimitiveCycleOf pos L p ↔ C04EvenLoops.IsPrimitiveCycleOf pos L p := by
  unfold IsPrimitiveCycleOf C04EvenLoops.IsPrimitiveCycleOf
  rw [isCycleOf_iff, stepOf_eq]

private theorem sameOrbit_iff (p₁ p₂ : ℕ × ℕ) :
    SameOrbit p₁ p₂ ↔ C04EvenLoops.SameOrbit p₁ p₂ := by
  unfold SameOrbit C04EvenLoops.SameOrbit
  rw [step_eq]

private theorem matN_eq (k : ℕ) : matN k = C04EvenLoops.matN k := rfl

private theorem matQ_eq (ks : List ℕ) : matQ ks = C04EvenLoops.matQ ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [matQ, C04EvenLoops.matQ, ih, matN_eq]

private theorem denomD_eq (ks : List ℕ) : denomD ks = C04EvenLoops.denomD ks := by
  unfold denomD C04EvenLoops.denomD
  rw [matQ_eq]

private theorem isValidPattern_iff (ks : List ℕ) :
    IsValidPattern ks ↔ C04EvenLoops.IsValidPattern ks := Iff.rfl

private theorem isUnimodular_iff (ks : List ℕ) :
    IsUnimodular ks ↔ C04EvenLoops.IsUnimodular ks := by
  unfold IsUnimodular C04EvenLoops.IsUnimodular
  rw [matQ_eq]

private theorem isPrimitivePattern_iff (ks : List ℕ) :
    IsPrimitivePattern ks ↔ C04EvenLoops.IsPrimitivePattern ks := Iff.rfl

private theorem isCyclicShift_iff (ks₁ ks₂ : List ℕ) :
    IsCyclicShift ks₁ ks₂ ↔ C04EvenLoops.IsCyclicShift ks₁ ks₂ := Iff.rfl

private theorem indepSetsCycle_eq (L : ℕ) :
    indepSetsCycle L = C04EvenLoops.indepSetsCycle L := by
  ext I
  simp only [indepSetsCycle, C04EvenLoops.indepSetsCycle, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rfl

private theorem indepSetSum_eq (L : ℕ) (k : Fin L → ℕ) :
    indepSetSum L k = C04EvenLoops.indepSetSum L k := by
  unfold indepSetSum C04EvenLoops.indepSetSum
  rw [indepSetsCycle_eq]

private theorem indepSetsPath_eq (m : ℕ) :
    indepSetsPath m = C04EvenLoops.indepSetsPath m := by
  ext I
  simp only [indepSetsPath, C04EvenLoops.indepSetsPath, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rfl

private theorem lucas_eq : ∀ n, lucas n = C04EvenLoops.lucas n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [lucas, C04EvenLoops.lucas, lucas_eq (n + 1), lucas_eq n]

private theorem matNQ_eq (k : ℕ) : matNQ k = C04EvenLoops.matNQ k := rfl

private theorem matQQ_eq (ks : List ℕ) : matQQ ks = C04EvenLoops.matQQ ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [matQQ, C04EvenLoops.matQQ, ih, matNQ_eq]

private theorem matP_eq (ks : List ℕ) : matP ks = C04EvenLoops.matP ks := by
  unfold matP C04EvenLoops.matP
  rw [matQQ_eq]

private theorem forwardStepQ_eq (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardStepQ k c v = C04EvenLoops.forwardStepQ k c v := rfl

private theorem forwardWalkQ_eq (ks : List ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardWalkQ ks c v = C04EvenLoops.forwardWalkQ ks c v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp [forwardWalkQ, C04EvenLoops.forwardWalkQ, ih, forwardStepQ_eq]

private theorem transVecQ_eq (ks : List ℕ) : transVecQ ks = C04EvenLoops.transVecQ ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [transVecQ, C04EvenLoops.transVecQ, ih, matP_eq]

private theorem matM_eq (k : ℕ) : matM k = C04EvenLoops.matM k := rfl

private theorem matMProd_eq (ks : List ℕ) : matMProd ks = C04EvenLoops.matMProd ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [matMProd, C04EvenLoops.matMProd, ih, matM_eq]

private theorem backwardStepZ_eq (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardStepZ k c v = C04EvenLoops.backwardStepZ k c v := rfl

private theorem backwardWalkZ_eq (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardWalkZ ks c v = C04EvenLoops.backwardWalkZ ks c v := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => simp [backwardWalkZ, C04EvenLoops.backwardWalkZ, ih, backwardStepZ_eq]

private theorem backwardTransZ_eq (ks : List ℕ) (c : ℤ) :
    backwardTransZ ks c = C04EvenLoops.backwardTransZ ks c := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [backwardTransZ, C04EvenLoops.backwardTransZ, ih, matM_eq]

private theorem mirrorParam_eq (K : ℕ) : mirrorParam K = C04EvenLoops.mirrorParam K := rfl

private theorem kSmall54_eq : kSmall54 = C04EvenLoops.kSmall54 := rfl
private theorem kSmall29_eq : kSmall29 = C04EvenLoops.kSmall29 := rfl
private theorem k12_eq : k12 = C04EvenLoops.k12 := rfl
private theorem k12Rev_eq : k12Rev = C04EvenLoops.k12Rev := rfl
private theorem terms12_eq : terms12 = C04EvenLoops.terms12 := rfl
private theorem k36_eq : k36 = C04EvenLoops.k36 := rfl

private theorem k12Fn_eq : k12Fn = C04EvenLoops.k12Fn := by
  funext j
  fin_cases j <;> rfl

private def toChallengeWitness (w : C04EvenLoops.LoopWitness) : LoopWitness :=
  ⟨w.len, w.sum, w.a, w.b, w.ks⟩

private theorem isVerifiedUnimodularLoop_toChallenge (w : C04EvenLoops.LoopWitness) :
    IsVerifiedUnimodularLoop (toChallengeWitness w) ↔ C04EvenLoops.IsVerifiedUnimodularLoop w := by
  unfold IsVerifiedUnimodularLoop C04EvenLoops.IsVerifiedUnimodularLoop toChallengeWitness
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, isUnimodular_iff, denomD_eq, step_eq]

private theorem conj_even_iff :
    C04EvenLoopsConjecture ↔ C04EvenLoops.C04EvenLoopsConjecture := by
  unfold C04EvenLoopsConjecture C04EvenLoops.C04EvenLoopsConjecture
  simp only [isPrimitiveCycleOf_iff]

private theorem conj_comb_iff :
    C04CombinatorialConjecture ↔ C04EvenLoops.C04CombinatorialConjecture := by
  unfold C04CombinatorialConjecture C04EvenLoops.C04CombinatorialConjecture
  simp only [isValidPattern_iff, isPrimitivePattern_iff, isUnimodular_iff]

/-! ### 1. Core 2-adic valuation, dynamics, transfer matrices, and Lucas lemmas (31 theorems) -/

theorem v2_zero : v2 0 = 0 := by
  rw [v2_eq]; exact C04EvenLoops.v2_zero

theorem v2_of_odd {m : ℕ} (hm : m % 2 = 1) : v2 m = 0 := by
  rw [v2_eq]; exact C04EvenLoops.v2_of_odd hm

theorem v2_two_mul {m : ℕ} (hm : m ≠ 0) : v2 (2 * m) = 1 + v2 m := by
  simp only [v2_eq]; exact C04EvenLoops.v2_two_mul hm

theorem v2_two_pow_mul {k q : ℕ} (hq : q % 2 = 1) : v2 (2 ^ k * q) = k := by
  rw [v2_eq]; exact C04EvenLoops.v2_two_pow_mul hq

theorem two_pow_v2_dvd (m : ℕ) : 2 ^ v2 m ∣ m := by
  rw [v2_eq]; exact C04EvenLoops.two_pow_v2_dvd m

theorem two_pow_v2_mul_oddPart (m : ℕ) : 2 ^ v2 m * oddPart m = m := by
  rw [v2_eq, oddPart_eq]; exact C04EvenLoops.two_pow_v2_mul_oddPart m

theorem oddPart_mod_two {m : ℕ} (hm : m ≠ 0) : oddPart m % 2 = 1 := by
  rw [oddPart_eq]; exact C04EvenLoops.oddPart_mod_two hm

theorem oddPart_pos {m : ℕ} (hm : m ≠ 0) : 0 < oddPart m := by
  rw [oddPart_eq]; exact C04EvenLoops.oddPart_pos hm

theorem v2_and_oddPart_eq_of_mul_odd {m k q : ℕ} (heq : m = 2 ^ k * q) (hq : q % 2 = 1) :
    v2 m = k ∧ oddPart m = q := by
  rw [v2_eq, oddPart_eq]; exact C04EvenLoops.v2_and_oddPart_eq_of_mul_odd heq hq

theorem v2_pos_of_even {m : ℕ} (hm : m ≠ 0) (hev : m % 2 = 0) : 1 ≤ v2 m := by
  rw [v2_eq]; exact C04EvenLoops.v2_pos_of_even hm hev

theorem stepNumOf_pos_and_even (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    2 ≤ stepNumOf pos p ∧ stepNumOf pos p % 2 = 0 := by
  rw [stepNumOf_eq]; exact C04EvenLoops.stepNumOf_pos_and_even pos hp

theorem stepNumOf_cast_int (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    (stepNumOf pos p : ℤ) = 2 * (p.2 : ℤ) + (p.1 : ℤ) + signInt pos := by
  rw [stepNumOf_eq, signInt_eq]; exact C04EvenLoops.stepNumOf_cast_int pos hp

theorem stepExpOf_pos (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    1 ≤ stepExpOf pos p := by
  rw [stepExpOf_eq]; exact C04EvenLoops.stepExpOf_pos pos hp

theorem isOddPair_stepOf (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) :
    IsOddPair (stepOf pos p) := by
  rw [stepOf_eq]; exact C04EvenLoops.isOddPair_stepOf pos hp

theorem isOddPair_stepOf_iterate (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    IsOddPair ((stepOf pos)^[n] p) := by
  rw [stepOf_eq]; exact C04EvenLoops.isOddPair_stepOf_iterate pos hp n

theorem stepOf_eq_pair (pos : Bool) (p : ℕ × ℕ) :
    stepOf pos p = (p.2, oddPart (stepNumOf pos p)) := by
  rw [stepOf_eq, oddPart_eq, stepNumOf_eq]; exact C04EvenLoops.stepOf_eq_pair pos p

theorem two_pow_stepExpOf_mul_next (pos : Bool) (p : ℕ × ℕ) :
    2 ^ stepExpOf pos p * (stepOf pos p).2 = stepNumOf pos p := by
  rw [stepExpOf_eq, stepOf_eq, stepNumOf_eq]; exact C04EvenLoops.two_pow_stepExpOf_mul_next pos p

theorem stepOf_and_exp_of_eq (pos : Bool) {p : ℕ × ℕ} {k q : ℕ}
    (heq : stepNumOf pos p = 2 ^ k * q) (hq : q % 2 = 1) :
    stepExpOf pos p = k ∧ stepOf pos p = (p.2, q) := by
  rw [stepExpOf_eq, stepOf_eq]
  exact C04EvenLoops.stepOf_and_exp_of_eq pos (stepNumOf_eq pos p ▸ heq) hq

theorem halvingPatternOf_length (pos : Bool) (p : ℕ × ℕ) (L : ℕ) :
    (halvingPatternOf pos p L).length = L := by
  rw [halvingPatternOf_eq]; exact C04EvenLoops.halvingPatternOf_length pos p L

theorem halvingPatternOf_getElem (pos : Bool) (p : ℕ × ℕ) (L j : ℕ) (hj : j < L) :
    (halvingPatternOf pos p L)[j]? = some (stepExpOf pos ((stepOf pos)^[j] p)) := by
  rw [halvingPatternOf_eq, stepExpOf_eq, stepOf_eq]
  rw [List.getElem?_eq_getElem (by rw [C04EvenLoops.halvingPatternOf_length]; exact hj)]
  rw [C04EvenLoops.halvingPatternOf_getElem pos p L j hj]

theorem halvingPatternOf_valid (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (L : ℕ) :
    IsValidPattern (halvingPatternOf pos p L) := by
  rw [halvingPatternOf_eq]; exact C04EvenLoops.halvingPatternOf_valid pos hp L

theorem matQ_nil : matQ [] = 1 := rfl

theorem matQ_cons (k : ℕ) (ks : List ℕ) : matQ (k :: ks) = matQ ks * matN k := rfl

theorem matQ_append (ks₁ ks₂ : List ℕ) : matQ (ks₁ ++ ks₂) = matQ ks₂ * matQ ks₁ := by
  simp only [matQ_eq]; exact C04EvenLoops.matQ_append ks₁ ks₂

theorem matQ_singleton (k : ℕ) : matQ [k] = matN k := by
  rw [matQ_eq, matN_eq]; exact C04EvenLoops.matQ_singleton k

theorem matQ_concat (ks : List ℕ) (k : ℕ) : matQ (ks ++ [k]) = matN k * matQ ks := by
  simp only [matQ_eq, matN_eq]; exact C04EvenLoops.matQ_concat ks k

theorem det_matN (k : ℕ) : (matN k).det = -((2 : ℤ) ^ k) :=
  C04EvenLoops.det_matN k

theorem det_matQ (ks : List ℕ) :
    (matQ ks).det = (-1 : ℤ) ^ ks.length * (2 : ℤ) ^ ks.sum := by
  rw [matQ_eq]; exact C04EvenLoops.det_matQ ks

theorem isUnimodular_iff_denomD (ks : List ℕ) :
    IsUnimodular ks ↔ denomD ks = (-1 : ℤ) ^ ks.length := by
  rw [isUnimodular_iff, denomD_eq]; exact C04EvenLoops.isUnimodular_iff_denomD ks

theorem lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) :
    lucas n = Nat.fib (n + 1) + Nat.fib (n - 1) := by
  rw [lucas_eq]; exact C04EvenLoops.lucas_eq_fib_add n hn

theorem two_mul_card_le_of_isIndepSetCycle {L : ℕ} (hL : 2 ≤ L) {I : Finset (Fin L)}
    (hI : IsIndepSetCycle L I) : 2 * I.card ≤ L :=
  C04EvenLoops.two_mul_card_le_of_isIndepSetCycle hL hI

/-! ### 2. Theorem 1: Trace formula, symmetries, affine equations, and unimodular criterion (48 theorems) -/

theorem trace_matQ_eq_indepSetSum {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) := by
  rw [matQ_eq, indepSetSum_eq]; exact C04EvenLoops.trace_matQ_eq_indepSetSum hL k

theorem two_pow_div_indepSetSum {L : ℕ} (hL : 2 ≤ L) {k : Fin L → ℕ} (hk : ∀ j, 1 ≤ k j) :
    2 ^ ((L + 1) / 2) ∣ indepSetSum L k := by
  rw [indepSetSum_eq]; exact C04EvenLoops.two_pow_div_indepSetSum hL hk

theorem two_pow_div_trace_matQ {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace := by
  rw [matQ_eq]; exact C04EvenLoops.two_pow_div_trace_matQ hL hk

theorem length_le_sum_of_valid {ks : List ℕ} (hk : IsValidPattern ks) :
    ks.length ≤ ks.sum :=
  C04EvenLoops.length_le_sum_of_valid hk

theorem denomD_mod_two_pow {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length := by
  rw [denomD_eq]; exact C04EvenLoops.denomD_mod_two_pow hL hk

theorem trace_matQ_rotate (ks : List ℕ) (r : ℕ) :
    (matQ (ks.rotate r)).trace = (matQ ks).trace := by
  simp only [matQ_eq]; exact C04EvenLoops.trace_matQ_rotate ks r

theorem denomD_rotate (ks : List ℕ) (r : ℕ) :
    denomD (ks.rotate r) = denomD ks := by
  simp only [denomD_eq]; exact C04EvenLoops.denomD_rotate ks r

theorem isUnimodular_rotate (ks : List ℕ) (r : ℕ) :
    IsUnimodular (ks.rotate r) ↔ IsUnimodular ks := by
  simp only [isUnimodular_iff]; exact C04EvenLoops.isUnimodular_rotate ks r

theorem indepSetSum_reverse {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k := by
  simp only [indepSetSum_eq]; exact C04EvenLoops.indepSetSum_reverse hL k

theorem trace_matQ_reverse (ks : List ℕ) :
    (matQ ks.reverse).trace = (matQ ks).trace := by
  simp only [matQ_eq]; exact C04EvenLoops.trace_matQ_reverse ks

theorem denomD_reverse (ks : List ℕ) :
    denomD ks.reverse = denomD ks := by
  simp only [denomD_eq]; exact C04EvenLoops.denomD_reverse ks

theorem isUnimodular_reverse (ks : List ℕ) :
    IsUnimodular ks.reverse ↔ IsUnimodular ks := by
  simp only [isUnimodular_iff]; exact C04EvenLoops.isUnimodular_reverse ks

theorem matN_four_swap {j k : ℕ} (hk : 2 ≤ k) :
    matN k * matN 3 * matN 1 * matN j =
      matN (k - 1) * matN 1 * matN 3 * matN (j + 1) :=
  C04EvenLoops.matN_four_swap hk

theorem card_indepSetsPath (m : ℕ) :
    (indepSetsPath m).card = Nat.fib (m + 2) := by
  rw [indepSetsPath_eq]; exact C04EvenLoops.card_indepSetsPath m

theorem card_indepSetsCycle_eq_lucas {L : ℕ} (hL : 2 ≤ L) :
    (indepSetsCycle L).card = lucas L := by
  rw [indepSetsCycle_eq, lucas_eq]; exact C04EvenLoops.card_indepSetsCycle_eq_lucas hL

theorem matQQ_eq_map_int (ks : List ℕ) :
    matQQ ks = (matQ ks).map (Int.cast : ℤ → ℚ) := by
  rw [matQQ_eq, matQ_eq]; exact C04EvenLoops.matQQ_eq_map_int ks

theorem trace_matQQ (ks : List ℕ) :
    (matQQ ks).trace = ((matQ ks).trace : ℚ) := by
  rw [matQQ_eq, matQ_eq]; exact C04EvenLoops.trace_matQQ ks

theorem det_matQQ (ks : List ℕ) :
    (matQQ ks).det = (-1 : ℚ) ^ ks.length * (2 : ℚ) ^ ks.sum := by
  rw [matQQ_eq]; exact C04EvenLoops.det_matQQ ks

theorem matP_nil : matP [] = 1 := by
  rw [matP_eq]; exact C04EvenLoops.matP_nil

theorem matP_cons (k : ℕ) (ks : List ℕ) :
    matP (k :: ks) = matP ks * (((2 : ℚ) ^ k)⁻¹ • matNQ k) := by
  simp only [matP_eq, matNQ_eq]; exact C04EvenLoops.matP_cons k ks

theorem trace_matP (ks : List ℕ) :
    (matP ks).trace = ((matQ ks).trace : ℚ) / (2 : ℚ) ^ ks.sum := by
  rw [matP_eq, matQ_eq]; exact C04EvenLoops.trace_matP ks

theorem det_matP (ks : List ℕ) :
    (matP ks).det = (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum := by
  rw [matP_eq]; exact C04EvenLoops.det_matP ks

theorem det_one_sub_matP (ks : List ℕ) :
    (1 - matP ks).det = (denomD ks : ℚ) / (2 : ℚ) ^ ks.sum := by
  rw [matP_eq, denomD_eq]; exact C04EvenLoops.det_one_sub_matP ks

theorem forwardStepQ_apply (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardStepQ k c v = ![v 1, (2 * v 1 + v 0 + c) / (2 : ℚ) ^ k] :=
  C04EvenLoops.forwardStepQ_apply k c v

theorem forwardWalkQ_eq_affine (ks : List ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardWalkQ ks c v = (matP ks).mulVec v + c • transVecQ ks := by
  rw [forwardWalkQ_eq, matP_eq, transVecQ_eq]; exact C04EvenLoops.forwardWalkQ_eq_affine ks c v

theorem matQQ_nonneg (ks : List ℕ) (i j : Fin 2) : 0 ≤ matQQ ks i j := by
  rw [matQQ_eq]; exact C04EvenLoops.matQQ_nonneg ks i j

theorem matQQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matQQ ks i j := by
  rw [matQQ_eq]; exact C04EvenLoops.matQQ_pos hL i j

theorem matP_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matP ks i j := by
  rw [matP_eq]; exact C04EvenLoops.matP_pos hL i j

theorem transVecQ_nonneg (ks : List ℕ) (i : Fin 2) : 0 ≤ transVecQ ks i := by
  rw [transVecQ_eq]; exact C04EvenLoops.transVecQ_nonneg ks i

theorem transVecQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i : Fin 2) :
    0 < transVecQ ks i := by
  rw [transVecQ_eq]; exact C04EvenLoops.transVecQ_pos hL i

theorem backwardStepZ_eq_affine (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardStepZ k c v = (matM k).mulVec v - c • ![1, 0] :=
  C04EvenLoops.backwardStepZ_eq_affine k c v

theorem backwardWalkZ_eq_affine (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardWalkZ ks c v = (matMProd ks).mulVec v + backwardTransZ ks c := by
  rw [backwardWalkZ_eq, matMProd_eq, backwardTransZ_eq]
  exact C04EvenLoops.backwardWalkZ_eq_affine ks c v

theorem forwardStepQ_backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardStepQ k (c : ℚ) (fun i => (backwardStepZ k c v i : ℚ)) = fun i => (v i : ℚ) :=
  C04EvenLoops.forwardStepQ_backwardStepZ k c v

theorem forwardWalkQ_backwardWalkZ (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardWalkQ ks (c : ℚ) (fun i => (backwardWalkZ ks c v i : ℚ)) = fun i => (v i : ℚ) := by
  rw [forwardWalkQ_eq]
  simpa only [backwardWalkZ_eq] using C04EvenLoops.forwardWalkQ_backwardWalkZ ks c v

theorem matM_mul_matP_single (k : ℕ) :
    (matM k).map (Int.cast : ℤ → ℚ) * (((2 : ℚ) ^ k)⁻¹ • matNQ k) = 1 :=
  C04EvenLoops.matM_mul_matP_single k

theorem matMProd_mul_matP (ks : List ℕ) :
    (matMProd ks).map (Int.cast : ℤ → ℚ) * matP ks = 1 := by
  rw [matMProd_eq, matP_eq]; exact C04EvenLoops.matMProd_mul_matP ks

theorem det_one_sub_matMProd_of_unimodular {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matMProd ks).det = 1 := by
  rw [matMProd_eq]; exact C04EvenLoops.det_one_sub_matMProd_of_unimodular ((isUnimodular_iff _).mp huni)

theorem one_sub_matP_mul_cayley_inv {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matP ks) * (((-1 : ℚ) ^ ks.length) • matQQ ks) = 1 := by
  rw [matP_eq, matQQ_eq]
  exact C04EvenLoops.one_sub_matP_mul_cayley_inv ((isUnimodular_iff _).mp huni)

theorem stepOf_iterate_eq_forwardWalkQ (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    (fun i : Fin 2 =>
      if i = 0 then (((stepOf pos)^[n] p).1 : ℚ) else (((stepOf pos)^[n] p).2 : ℚ)) =
      forwardWalkQ (halvingPatternOf pos p n) (signInt pos : ℚ)
        (fun i : Fin 2 => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) := by
  rw [stepOf_eq, forwardWalkQ_eq, halvingPatternOf_eq, signInt_eq]
  exact C04EvenLoops.stepOf_iterate_eq_forwardWalkQ pos hp n

theorem cycle_fixed_point_forwardWalkQ (pos : Bool) {L : ℕ} {p : ℕ × ℕ}
    (hcyc : IsCycleOf pos L p) :
    let v : Fin 2 → ℚ := fun i => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)
    (1 - matP (halvingPatternOf pos p L)).mulVec v =
      (signInt pos : ℚ) • transVecQ (halvingPatternOf pos p L) := by
  dsimp only
  rw [matP_eq, transVecQ_eq, halvingPatternOf_eq, signInt_eq]
  exact C04EvenLoops.cycle_fixed_point_forwardWalkQ pos ((isCycleOf_iff pos L p).mp hcyc)

theorem cycle_unique_of_denomD_ne_zero (pos : Bool) {L : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : IsCycleOf pos L p₁) (h₂ : IsCycleOf pos L p₂)
    (hpat : halvingPatternOf pos p₁ L = halvingPatternOf pos p₂ L)
    (hD : denomD (halvingPatternOf pos p₁ L) ≠ 0) : p₁ = p₂ := by
  rw [halvingPatternOf_eq, halvingPatternOf_eq] at hpat
  rw [halvingPatternOf_eq, denomD_eq] at hD
  exact C04EvenLoops.cycle_unique_of_denomD_ne_zero pos
    ((isCycleOf_iff pos L p₁).mp h₁) ((isCycleOf_iff pos L p₂).mp h₂) hpat hD

theorem backwardWalkZ_odd (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks)
    (u : Fin 2 → ℤ) (hu : ∀ i, u i % 2 = 1) :
    ∀ i, backwardWalkZ ks (signInt pos) u i % 2 = 1 := by
  intro i
  rw [backwardWalkZ_eq, signInt_eq]
  exact C04EvenLoops.backwardWalkZ_odd pos ks hval u hu i

theorem unimodular_criterion_even {ks : List ℕ} (hL : 2 ≤ ks.length) (hev : Even ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks := by
  simpa only [isPrimitiveCycleOf_iff, halvingPatternOf_eq] using
    C04EvenLoops.unimodular_criterion_even hL hev hval hprim ((isUnimodular_iff _).mp huni)

theorem unimodular_criterion_odd {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ,
      IsPrimitiveMirrorCycle ks.length p ∧ halvingPatternOf false p ks.length = ks := by
  simpa only [isPrimitiveCycleOf_iff, halvingPatternOf_eq] using
    C04EvenLoops.unimodular_criterion_odd hL hodd hval hprim ((isUnimodular_iff _).mp huni)

theorem unimodular_odd_neg_rat_fixed_point {ks : List ℕ} (hL : 3 ≤ ks.length)
    (hodd : Odd ks.length) (huni : IsUnimodular ks) {v : Fin 2 → ℚ}
    (hfix : forwardWalkQ ks 1 v = v) :
    v 0 < 0 ∧ v 1 < 0 := by
  rw [forwardWalkQ_eq] at hfix
  exact C04EvenLoops.unimodular_odd_neg_rat_fixed_point hL hodd ((isUnimodular_iff _).mp huni) hfix

theorem unimodular_odd_no_pos_cycle {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (huni : IsUnimodular ks) {p : ℕ × ℕ} (hcyc : IsCycle ks.length p) :
    halvingPatternOf true p ks.length ≠ ks := by
  rw [halvingPatternOf_eq]
  exact C04EvenLoops.unimodular_odd_no_pos_cycle hL hodd
    ((isUnimodular_iff _).mp huni) ((isCycleOf_iff true ks.length p).mp hcyc)

theorem combinatorial_implies_even_loops :
    C04CombinatorialConjecture → C04EvenLoopsConjecture := by
  rw [conj_comb_iff, conj_even_iff]
  exact C04EvenLoops.combinatorial_implies_even_loops

theorem even_loops_implies_infinite_cycles :
    C04EvenLoopsConjecture → {p : ℕ × ℕ | ∃ L, IsPrimitiveCycle L p}.Infinite := by
  rw [conj_even_iff]
  have hset : {p : ℕ × ℕ | ∃ L, IsPrimitiveCycle L p} =
      {p : ℕ × ℕ | ∃ L, C04EvenLoops.IsPrimitiveCycle L p} := by
    ext p; simp only [Set.mem_ofPred_eq, isPrimitiveCycleOf_iff]
  rw [hset]
  exact C04EvenLoops.even_loops_implies_infinite_cycles

/-! ### 3. Theorem 2: Sign law, Jensen floor, finiteness, carry lemma, unimodular cap (10 theorems) -/

theorem cycle_len_one_pos {p : ℕ × ℕ} (hcyc : IsCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf true p 1 = [2] := by
  rw [halvingPatternOf_eq]
  exact C04EvenLoops.cycle_len_one_pos ((isCycleOf_iff true 1 p).mp hcyc)

theorem cycle_len_one_neg {p : ℕ × ℕ} (hcyc : IsMirrorCycle 1 p) :
    p = (1, 1) ∧ halvingPatternOf false p 1 = [1] := by
  rw [halvingPatternOf_eq]
  exact C04EvenLoops.cycle_len_one_neg ((isCycleOf_iff false 1 p).mp hcyc)

theorem sign_law_pos {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    0 < denomD (halvingPatternOf true p L) := by
  rw [halvingPatternOf_eq, denomD_eq]
  exact C04EvenLoops.sign_law_pos ((isCycleOf_iff true L p).mp hcyc)

theorem sign_law_neg {L : ℕ} {p : ℕ × ℕ} (hcyc : IsMirrorCycle L p) :
    denomD (halvingPatternOf false p L) < 0 := by
  rw [halvingPatternOf_eq, denomD_eq]
  exact C04EvenLoops.sign_law_neg ((isCycleOf_iff false L p).mp hcyc)

theorem two_pow_sum_gt_three_pow {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) :
    3 ^ L < 2 ^ (halvingPatternOf true p L).sum := by
  rw [halvingPatternOf_eq]
  exact C04EvenLoops.two_pow_sum_gt_three_pow ((isCycleOf_iff true L p).mp hcyc)

theorem finite_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsCycle L p}.Finite := by
  have hset : {p : ℕ × ℕ | IsCycle L p} = {p : ℕ × ℕ | C04EvenLoops.IsCycle L p} := by
    ext p; exact isCycleOf_iff true L p
  rw [hset]
  exact C04EvenLoops.finite_cycles_of_length L hL

theorem finite_primitive_cycles_of_length (L : ℕ) (hL : 1 ≤ L) :
    {p : ℕ × ℕ | IsPrimitiveCycle L p}.Finite := by
  have hset : {p : ℕ × ℕ | IsPrimitiveCycle L p} =
      {p : ℕ × ℕ | C04EvenLoops.IsPrimitiveCycle L p} := by
    ext p; exact isPrimitiveCycleOf_iff true L p
  rw [hset]
  exact C04EvenLoops.finite_primitive_cycles_of_length L hL

theorem carry_lemma_nat (n : ℕ) (l : List ℕ) (M : ℕ)
    (hlen : l.length = n) (hn : 1 ≤ n) (hsum : (l.map (fun x => 2 ^ x)).sum = 2 ^ M)
    (a : ℕ) (ha : a ∈ l) : M ≤ a + n - 1 :=
  C04EvenLoops.carry_lemma_nat n l M hlen hn hsum a ha

theorem carry_lemma_int {N : ℕ} (hN : 1 ≤ N) (e : Fin N → ℤ)
    (hsum : ∑ r : Fin N, (2 : ℚ) ^ (e r) = 1) (r : Fin N) :
    -((N : ℤ) - 1) ≤ e r :=
  C04EvenLoops.carry_lemma_int hN e hsum r

theorem unimodular_sum_le {ks : List ℕ} (hL : 2 ≤ ks.length) (huni : IsUnimodular ks) :
    ks.sum ≤ ks.length + lucas ks.length - 1 := by
  rw [lucas_eq]
  exact C04EvenLoops.unimodular_sum_le hL ((isUnimodular_iff _).mp huni)

/-! ### 4. Proposition 3: Infinite 5-cycle family for the mirror map `T_{-1}` (9 theorems) -/

theorem eleven_dvd_two_pow_add_seven {K : ℕ} (hK : K % 10 = 1) :
    11 ∣ 2 ^ (K + 1) + 7 :=
  C04EvenLoops.eleven_dvd_two_pow_add_seven hK

theorem eleven_mul_mirrorParam {K : ℕ} (hK : K % 10 = 1) :
    11 * mirrorParam K = 2 ^ (K + 1) + 7 :=
  C04EvenLoops.eleven_mul_mirrorParam hK

theorem mirrorParam_mod_eight {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    mirrorParam K % 8 = 5 :=
  C04EvenLoops.mirrorParam_mod_eight hK11 hK

theorem mirrorParam_ge_five {K : ℕ} (hK11 : 11 ≤ K) (hK : K % 10 = 1) :
    5 ≤ mirrorParam K :=
  C04EvenLoops.mirrorParam_ge_five hK11 hK

theorem matQ_mirror_five (K : ℕ) :
    matQ [1, 1, 1, 1, K] = !![16 * (2 : ℤ) ^ K, 44 * (2 : ℤ) ^ K; 44, 120] := by
  rw [matQ_eq]; exact C04EvenLoops.matQ_mirror_five K

theorem trace_matQ_mirror_five (K : ℕ) :
    (matQ [1, 1, 1, 1, K]).trace = (2 : ℤ) ^ (K + 4) + 120 := by
  rw [matQ_eq]; exact C04EvenLoops.trace_matQ_mirror_five K

theorem denomD_mirror_five (K : ℕ) :
    denomD [1, 1, 1, 1, K] = -121 := by
  rw [denomD_eq]; exact C04EvenLoops.denomD_mirror_five K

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
  dsimp only
  simp only [mirrorParam_eq, isPrimitiveCycleOf_iff, halvingPatternOf_eq, denomD_eq, mirrorStep_eq]
  exact C04EvenLoops.mirror_five_cycle hK11 hK

theorem mirror_infinite_five_cycles :
    {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p}.Infinite := by
  have hset : {p : ℕ × ℕ | IsPrimitiveMirrorCycle 5 p} =
      {p : ℕ × ℕ | C04EvenLoops.IsPrimitiveMirrorCycle 5 p} := by
    ext p; exact isPrimitiveCycleOf_iff false 5 p
  rw [hset]
  exact C04EvenLoops.mirror_infinite_five_cycles

/-! ### 5. Small loops, worked examples, 12-cycle witness, and controls (13 theorems) -/

theorem small_loop_1 :
    IsPrimitiveCycle 1 (1, 1) ∧
      halvingPatternOf true (1, 1) 1 = [2] ∧
      ([2] : List ℕ).sum = 2 ∧
      denomD [2] = 1 := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, denomD_eq]
  exact C04EvenLoops.small_loop_1

theorem small_loop_2 :
    IsPrimitiveCycle 2 (1, 3) ∧
      halvingPatternOf true (1, 3) 2 = [3, 1] ∧
      ([3, 1] : List ℕ).sum = 4 ∧
      denomD [3, 1] = 3 := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, denomD_eq]
  exact C04EvenLoops.small_loop_2

theorem small_loop_54 :
    IsPrimitiveCycle 54 (109, 615) ∧
      halvingPatternOf true (109, 615) 54 = kSmall54 ∧
      kSmall54.sum = 91 ∧
      denomD kSmall54 = 16638719030521076910129153 ∧
      (∀ j < 54, 109 ≤ (step^[j] (109, 615)).1) := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, kSmall54_eq, denomD_eq, step_eq]
  exact C04EvenLoops.small_loop_54

theorem small_loop_29 :
    IsPrimitiveCycle 29 (2199, 6667) ∧
      halvingPatternOf true (2199, 6667) 29 = kSmall29 ∧
      kSmall29.sum = 48 ∧
      denomD kSmall29 = 245020229631 ∧
      (∀ j < 29, 2199 ≤ (step^[j] (2199, 6667)).1) := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, kSmall29_eq, denomD_eq, step_eq]
  exact C04EvenLoops.small_loop_29

theorem worked_example_3_5 :
    step^[5] (3, 5) = (3, 1) ∧
      step^[6] (3, 5) = (1, 3) ∧
      step^[8] (3, 5) = (1, 3) ∧
      halvingPatternOf true (3, 5) 8 = [1, 2, 1, 3, 4, 1, 3, 1] := by
  simp only [step_eq, halvingPatternOf_eq]
  exact C04EvenLoops.worked_example_3_5

theorem length2_rational_examples :
    forwardWalkQ [1, 4] 1 ![17 / 11, 3 / 11] = ![17 / 11, 3 / 11] ∧
      forwardWalkQ [1, 2] 1 ![-5, -3] = ![-5, -3] := by
  simp only [forwardWalkQ_eq]
  exact C04EvenLoops.length2_rational_examples

theorem smallest_12_cycle :
    IsPrimitiveCycle 12 (768247, 3121313) ∧
      halvingPatternOf true (768247, 3121313) 12 = k12 ∧
      k12.sum = 20 ∧
      (matQ k12).trace = 1048576 ∧
      IsUnimodular k12 ∧
      denomD k12 = 1 ∧
      (∀ j < 12, 768247 ≤ (step^[j] (768247, 3121313)).1) := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, k12_eq, matQ_eq,
    isUnimodular_iff, denomD_eq, step_eq]
  exact C04EvenLoops.smallest_12_cycle

theorem smallest_12_cycle_table :
    ∀ j : Fin 12, (step^[j.val] (768247, 3121313)).1 = terms12.getD j.val 0 := by
  intro j
  rw [step_eq, C04EvenLoops.smallest_12_cycle_table j]
  rw [terms12_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  rfl

theorem smallest_12_cycle_linear_closure :
    forwardWalkQ k12 1 ![768247, 3121313] = ![768247, 3121313] ∧
      (44800 * (768247 : ℤ) + 118016 * 3121313 + 342528 = 2 ^ 19 * 768247) ∧
      (364032 * (768247 : ℤ) + 958976 * 3121313 + 3152896 = 2 ^ 20 * 3121313) := by
  rw [forwardWalkQ_eq, k12_eq]
  exact C04EvenLoops.smallest_12_cycle_linear_closure

theorem reversal_twin_12_cycle :
    IsPrimitiveCycle 12 (1102001, 4297121) ∧
      halvingPatternOf true (1102001, 4297121) 12 = k12Rev ∧
      k12Rev.sum = 20 ∧
      IsUnimodular k12Rev ∧
      denomD k12Rev = 1 ∧
      IsCyclicShift k12.reverse k12Rev ∧
      ¬ IsCyclicShift k12 k12Rev ∧
      (∀ j < 12, 1102001 ≤ (step^[j] (1102001, 4297121)).1) := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, k12_eq, k12Rev_eq,
    isUnimodular_iff, denomD_eq, isCyclicShift_iff, step_eq]
  exact C04EvenLoops.reversal_twin_12_cycle

theorem indepSet_12_exact_sum :
    (indepSetsCycle 12).card = 322 ∧
      lucas 12 = 322 ∧
      indepSetSum 12 k12Fn = 2 ^ 20 ∧
      6 * 2 ^ 8 + 47 * 2 ^ 9 + 97 * 2 ^ 10 + 71 * 2 ^ 11 +
        42 * 2 ^ 12 + 44 * 2 ^ 13 + 15 * 2 ^ 14 = 2 ^ 20 := by
  rw [indepSetsCycle_eq, lucas_eq, indepSetSum_eq, k12Fn_eq]
  have h := C04EvenLoops.indepSet_12_exact
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem k12_exponent_mutations_break_D1 :
    (∀ i : Fin 12, denomD (k12.set i.val (k12.getD i.val 0 + 1)) ≠ 1) ∧
    (∀ i : Fin 12, 1 < k12.getD i.val 0 → denomD (k12.set i.val (k12.getD i.val 0 - 1)) ≠ 1) ∧
    ((List.finRange 12).countP (fun i => 1 < k12.getD i.val 0) = 6) := by
  have hget : ∀ i : Fin 12, k12.getD i.val 0 = C04EvenLoops.k12[i.val] := fun i => by
    fin_cases i <;> rfl
  have h := C04EvenLoops.k12_exponent_mutations_break_D1
  refine ⟨fun i => ?_, fun i hgt => ?_, by decide⟩
  · rw [hget i, k12_eq, denomD_eq]
    exact h.1 i
  · rw [hget i] at hgt ⊢
    rw [k12_eq, denomD_eq]
    exact h.2.1 i hgt

theorem k12_neighbor_perturbations_collapse :
    step^[63] (768245, 3121313) = (1, 1) ∧
      step^[225] (768249, 3121313) = (1, 3) ∧
      step^[165] (768247, 3121311) = (1, 3) ∧
      step^[151] (768247, 3121315) = (1, 1) := by
  simp only [step_eq]
  exact C04EvenLoops.k12_neighbor_perturbations_collapse

/-! ### 6. Proposition 4: Monotonicity pruning and complete unimodular census for even `L ≤ 12` (11 theorems) -/

theorem indepSetSum_mono {L : ℕ} (hL : 2 ≤ L) {k₁ k₂ : Fin L → ℕ}
    (hle : ∀ j, k₁ j ≤ k₂ j) :
    indepSetSum L k₂ * 2 ^ (∑ j : Fin L, k₁ j) ≤
      indepSetSum L k₁ * 2 ^ (∑ j : Fin L, k₂ j) := by
  simp only [indepSetSum_eq]
  exact C04EvenLoops.indepSetSum_mono hL hle

theorem unimodular_trace_lower_bound {ks₁ ks₂ : List ℕ}
    (hL : 2 ≤ ks₁.length) (hlen : ks₁.length = ks₂.length)
    (hle : ∀ i < ks₁.length, ks₁.getD i 0 ≤ ks₂.getD i 0)
    (huni : IsUnimodular ks₂) :
    ((2 : ℤ) ^ ks₁.sum) ≤ (matQ ks₁).trace := by
  have hle' : ∀ i (hi : i < ks₁.length), ks₁[i] ≤ ks₂[i]'(hlen ▸ hi) := fun i hi => by
    have h := hle i hi
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi),
      Option.getD_some, Option.getD_some] at h
  have hnat := C04EvenLoops.unimodular_trace_lower_bound hL hlen hle' ((isUnimodular_iff _).mp huni)
  rw [matQ_eq, ← C04EvenLoops.traceNat_eq]
  exact_mod_cast hnat

theorem exists_rotate_last_max {ks : List ℕ} (hne : ks ≠ []) :
    ∃ r < ks.length, ∃ pre : List ℕ, ∃ kLast : ℕ,
      ks.rotate r = pre ++ [kLast] ∧ ∀ x ∈ pre, x ≤ kLast :=
  C04EvenLoops.exists_rotate_last_max hne

theorem no_unimodular_L2 {ks : List ℕ} (hlen : ks.length = 2) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_L2 hlen hval

theorem no_unimodular_L4 {ks : List ℕ} (hlen : ks.length = 4) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_L4 hlen hval

theorem no_unimodular_L6 {ks : List ℕ} (hlen : ks.length = 6) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_L6 hlen hval

theorem no_unimodular_L8 {ks : List ℕ} (hlen : ks.length = 8) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_L8 hlen hval

theorem no_unimodular_L10 {ks : List ℕ} (hlen : ks.length = 10) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_L10 hlen hval

theorem no_unimodular_even_le_10 {L : ℕ} (hev : Even L) (hL2 : 2 ≤ L) (hL10 : L ≤ 10)
    {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rw [isUnimodular_iff]; exact C04EvenLoops.no_unimodular_even_le_10 hev hL2 hL10 hlen hval

theorem unimodular_L12_classification {ks : List ℕ} (hlen : ks.length = 12)
    (hval : IsValidPattern ks) (huni : IsUnimodular ks) :
    IsCyclicShift ks k12 ∨ IsCyclicShift ks k12Rev := by
  simp only [isCyclicShift_iff, k12_eq, k12Rev_eq]
  exact C04EvenLoops.unimodular_L12_classification hlen hval ((isUnimodular_iff _).mp huni)

theorem unimodular_cycles_L12_exact {p : ℕ × ℕ} (hcyc : IsCycle 12 p)
    (huni : IsUnimodular (halvingPatternOf true p 12)) :
    (∃ r < 12, step^[r] p = (768247, 3121313)) ∨
      (∃ r < 12, step^[r] p = (1102001, 4297121)) := by
  simp only [step_eq]
  rw [halvingPatternOf_eq, isUnimodular_iff] at huni
  exact C04EvenLoops.unimodular_cycles_L12_exact ((isCycleOf_iff true 12 p).mp hcyc) huni

/-! ### 7. Proposition 5: Orbit disjointness, all 333 verified cycles (`L = 12..36`), and `L = 36` witness (6 theorems) -/

theorem step_iterate_mod_of_cycle {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) (n : ℕ) :
    step^[n % L] p = step^[n] p := by
  simp only [step_eq]
  exact C04EvenLoops.step_iterate_mod_of_cycle ((isCycleOf_iff true L p).mp hcyc) n

theorem orbits_disjoint_of_ne_min_or_len {L₁ L₂ : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h1 : IsPrimitiveCycle L₁ p₁) (hm1 : ∀ j < L₁, p₁.1 ≤ (step^[j] p₁).1)
    (h2 : IsPrimitiveCycle L₂ p₂) (hm2 : ∀ j < L₂, p₂.1 ≤ (step^[j] p₂).1)
    (hne : L₁ ≠ L₂ ∨ p₁.1 ≠ p₂.1) : ¬ SameOrbit p₁ p₂ := by
  rw [sameOrbit_iff]
  simp only [step_eq] at hm1 hm2
  exact C04EvenLoops.orbits_disjoint_of_ne_min_or_len
    ((isPrimitiveCycleOf_iff true L₁ p₁).mp h1) hm1
    ((isPrimitiveCycleOf_iff true L₂ p₂).mp h2) hm2 hne

theorem exists_primitive_unimodular_cycle_even_12_to_36 {L : ℕ}
    (hev : Even L) (h12 : 12 ≤ L) (h36 : L ≤ 36) :
    ∃ a b : ℕ, ∃ ks : List ℕ,
      ks.length = L ∧
      IsPrimitiveCycle L (a, b) ∧
      halvingPatternOf true (a, b) L = ks ∧
      IsUnimodular ks ∧
      denomD ks = 1 := by
  simpa only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, isUnimodular_iff, denomD_eq] using
    C04EvenLoops.exists_primitive_unimodular_cycle_even_12_to_36 hev h12 h36

theorem headline_L36_cycle :
    IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧
      halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧
      k36.sum = 59 ∧
      IsUnimodular k36 ∧
      denomD k36 = 1 ∧
      3 ^ 36 < 2 ^ 59 ∧
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1) := by
  simp only [isPrimitiveCycleOf_iff, halvingPatternOf_eq, k36_eq, isUnimodular_iff,
    denomD_eq, step_eq]
  exact C04EvenLoops.headline_L36_cycle

theorem length2_small_patterns_classification {k₁ k₂ : ℕ}
    (h1lo : 1 ≤ k₁) (h1hi : k₁ ≤ 4) (h2lo : 1 ≤ k₂) (h2hi : k₂ ≤ 4) :
    (∃ p : ℕ × ℕ, IsCycle 2 p ∧ halvingPatternOf true p 2 = [k₁, k₂]) ↔
      (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 2 ∧ k₂ = 2) ∨ (k₁ = 3 ∧ k₂ = 1) := by
  simp only [isCycleOf_iff, halvingPatternOf_eq]
  exact C04EvenLoops.length2_small_patterns_classification h1lo h1hi h2lo h2hi

private theorem filter_len_map_toChallenge (L : ℕ) (ws : List C04EvenLoops.LoopWitness) :
    ((ws.map toChallengeWitness).filter (fun w => w.len == L)).length =
      (ws.filter (fun w => w.len == L)).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.filter_cons, toChallengeWitness]
    cases (w.len == L) <;> simp [ih]

private theorem filter_len_eq_of_all_eq {L : ℕ} {ws : List C04EvenLoops.LoopWitness}
    (h : ∀ w ∈ ws, w.len = L) : ws.filter (fun w => w.len == L) = ws :=
  List.filter_eq_self.mpr fun w hw => beq_iff_eq.mpr (h w hw)

private theorem filter_len_eq_nil_of_all_ne {L : ℕ} {ws : List C04EvenLoops.LoopWitness}
    (h : ∀ w ∈ ws, w.len ≠ L) : ws.filter (fun w => w.len == L) = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : (w.len == L) = false := beq_false_of_ne (h w List.mem_cons_self)
    simp only [List.filter_cons, hw]
    exact ih fun u hu => h u (List.mem_cons_of_mem w hu)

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
        ∀ w ∈ ws, w.len = L → ∃ u ∈ ws, u.len = L ∧ IsCyclicShift w.ks.reverse u.ks) := by
  have hp5 := C04EvenLoops.paper_prop5_census_36
  rcases hp5 with ⟨⟨hlen333, hverified, hdisj⟩, _, ⟨hcounts, hheads, hbounds⟩, _, hrev⟩
  rcases hbounds with ⟨hb12, hb14, hb16, hb18, hb20, hb22, hb24, hb26, hb28, hb30, hb32, hb34, hb36⟩
  rcases hrev with ⟨_, hr12, hr14, hr16, hr18, hr20, hr22⟩
  refine ⟨C04EvenLoops.loopsAll333.map toChallengeWitness, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hlen333]
  · intro w hw
    rcases List.mem_map.mp hw with ⟨w0, hw0, rfl⟩
    exact (isVerifiedUnimodularLoop_toChallenge w0).mpr (hverified w0 hw0)
  · rw [List.pairwise_map]
    refine hdisj.imp fun {w₁ w₂} h => ?_
    simpa only [toChallengeWitness, sameOrbit_iff] using h
  · have hfilt : ∀ L : ℕ,
        (C04EvenLoops.loopsAll333.filter (fun w => w.len == L)).length =
          (if L = 12 then C04EvenLoops.loops12.length else 0) +
          (if L = 14 then C04EvenLoops.loops14.length else 0) +
          (if L = 16 then C04EvenLoops.loops16.length else 0) +
          (if L = 18 then C04EvenLoops.loops18.length else 0) +
          (if L = 20 then C04EvenLoops.loops20.length else 0) +
          (if L = 22 then C04EvenLoops.loops22.length else 0) +
          (if L = 24 then C04EvenLoops.loops24.length else 0) +
          (if L = 26 then C04EvenLoops.loops26.length else 0) +
          (if L = 28 then C04EvenLoops.loops28.length else 0) +
          (if L = 30 then C04EvenLoops.loops30.length else 0) +
          (if L = 32 then C04EvenLoops.loops32.length else 0) +
          (if L = 34 then C04EvenLoops.loops34.length else 0) +
          (if L = 36 then C04EvenLoops.loops36.length else 0) := fun L => by
      have hsub : ∀ {K : ℕ} {ls : List C04EvenLoops.LoopWitness},
          (∀ w ∈ ls, w.len = K) →
          (ls.filter (fun w => w.len == L)).length = if L = K then ls.length else 0 := by
        intro K ls hall
        by_cases hLK : L = K
        · subst hLK; simp only [↓reduceIte, filter_len_eq_of_all_eq hall]
        · simp only [hLK, ↓reduceIte]
          rw [filter_len_eq_nil_of_all_ne (L := L) (fun w hw => by rw [hall w hw]; exact Ne.symm hLK)]
          rfl
      unfold C04EvenLoops.loopsAll333
      simp only [List.filter_append, List.length_append]
      rw [hsub (fun w hw => (hb12 w hw).1), hsub (fun w hw => (hb14 w hw).1),
          hsub (fun w hw => (hb16 w hw).1), hsub (fun w hw => (hb18 w hw).1),
          hsub (fun w hw => (hb20 w hw).1), hsub (fun w hw => (hb22 w hw).1),
          hsub (fun w hw => (hb24 w hw).1), hsub (fun w hw => (hb26 w hw).1),
          hsub (fun w hw => (hb28 w hw).1), hsub (fun w hw => (hb30 w hw).1),
          hsub (fun w hw => (hb32 w hw).1), hsub (fun w hw => (hb34 w hw).1),
          hsub (fun w hw => (hb36 w hw).1)]
    have hcl := List.cons.inj hcounts
    have hl12 : C04EvenLoops.loops12.length = 2 := by
      have := congrArg (fun l => l.getD 0 0) hcounts; simpa using this
    have hl14 : C04EvenLoops.loops14.length = 6 := by
      have := congrArg (fun l => l.getD 1 0) hcounts; simpa using this
    have hl16 : C04EvenLoops.loops16.length = 30 := by
      have := congrArg (fun l => l.getD 2 0) hcounts; simpa using this
    have hl18 : C04EvenLoops.loops18.length = 52 := by
      have := congrArg (fun l => l.getD 3 0) hcounts; simpa using this
    have hl20 : C04EvenLoops.loops20.length = 46 := by
      have := congrArg (fun l => l.getD 4 0) hcounts; simpa using this
    have hl22 : C04EvenLoops.loops22.length = 172 := by
      have := congrArg (fun l => l.getD 5 0) hcounts; simpa using this
    have hl24 : C04EvenLoops.loops24.length = 4 := by
      have := congrArg (fun l => l.getD 6 0) hcounts; simpa using this
    have hl26 : C04EvenLoops.loops26.length = 3 := by
      have := congrArg (fun l => l.getD 7 0) hcounts; simpa using this
    have hl28 : C04EvenLoops.loops28.length = 2 := by
      have := congrArg (fun l => l.getD 8 0) hcounts; simpa using this
    have hl30 : C04EvenLoops.loops30.length = 1 := by
      have := congrArg (fun l => l.getD 9 0) hcounts; simpa using this
    have hl32 : C04EvenLoops.loops32.length = 10 := by
      have := congrArg (fun l => l.getD 10 0) hcounts; simpa using this
    have hl34 : C04EvenLoops.loops34.length = 4 := by
      have := congrArg (fun l => l.getD 11 0) hcounts; simpa using this
    have hl36 : C04EvenLoops.loops36.length = 1 := by
      have := congrArg (fun l => l.getD 12 0) hcounts; simpa using this
    simp only [List.map_cons, List.map_nil, filter_len_map_toChallenge, hfilt]
    simp [hl12, hl14, hl16, hl18, hl20, hl22, hl24, hl26, hl28, hl30, hl32, hl34, hl36]
  · intro L minA hmem
    have mem_of_len : ∀ {w0 : C04EvenLoops.LoopWitness}, w0 ∈ C04EvenLoops.loopsAll333 →
        (w0 ∈ C04EvenLoops.loops12 ∨ w0 ∈ C04EvenLoops.loops14 ∨ w0 ∈ C04EvenLoops.loops16 ∨
         w0 ∈ C04EvenLoops.loops18 ∨ w0 ∈ C04EvenLoops.loops20 ∨ w0 ∈ C04EvenLoops.loops22 ∨
         w0 ∈ C04EvenLoops.loops24 ∨ w0 ∈ C04EvenLoops.loops26 ∨ w0 ∈ C04EvenLoops.loops28 ∨
         w0 ∈ C04EvenLoops.loops30 ∨ w0 ∈ C04EvenLoops.loops32 ∨ w0 ∈ C04EvenLoops.loops34 ∨
         w0 ∈ C04EvenLoops.loops36) := fun hw0 => by
      unfold C04EvenLoops.loopsAll333 at hw0
      simp only [List.mem_append, or_assoc] at hw0
      exact hw0
    have mkCase : ∀ {ls : List C04EvenLoops.LoopWitness} {K m : ℕ},
        (∀ w ∈ ls, w ∈ C04EvenLoops.loopsAll333) →
        ls.head?.map (·.a) = some m →
        (∀ w ∈ ls, w.len = K ∧ m ≤ w.a) →
        (∀ w ∈ C04EvenLoops.loopsAll333, w.len = K → w ∈ ls) →
        (∃ w ∈ C04EvenLoops.loopsAll333.map toChallengeWitness, w.len = K ∧ w.a = m) ∧
        (∀ w ∈ C04EvenLoops.loopsAll333.map toChallengeWitness, w.len = K → m ≤ w.a) := by
      intro ls K m hsub hhd hbd huniq
      cases hls : ls with
      | nil => simp [hls] at hhd
      | cons x xs =>
        simp only [hls, List.head?_cons, Option.map_some, Option.some.injEq] at hhd
        have hx_ls : x ∈ ls := by rw [hls]; exact List.mem_cons_self
        refine ⟨⟨toChallengeWitness x, List.mem_map_of_mem (hsub x hx_ls),
          (hbd x hx_ls).1, hhd⟩, fun w hw hlen => ?_⟩
        rcases List.mem_map.mp hw with ⟨w0, hw0, rfl⟩
        exact (hbd w0 (huniq w0 hw0 hlen)).2
    have hcases : ∀ {w0 : C04EvenLoops.LoopWitness} (hw0 : w0 ∈ C04EvenLoops.loopsAll333),
        (w0.len = 12 → w0 ∈ C04EvenLoops.loops12) ∧
        (w0.len = 14 → w0 ∈ C04EvenLoops.loops14) ∧
        (w0.len = 16 → w0 ∈ C04EvenLoops.loops16) ∧
        (w0.len = 18 → w0 ∈ C04EvenLoops.loops18) ∧
        (w0.len = 20 → w0 ∈ C04EvenLoops.loops20) ∧
        (w0.len = 22 → w0 ∈ C04EvenLoops.loops22) ∧
        (w0.len = 24 → w0 ∈ C04EvenLoops.loops24) ∧
        (w0.len = 26 → w0 ∈ C04EvenLoops.loops26) ∧
        (w0.len = 28 → w0 ∈ C04EvenLoops.loops28) ∧
        (w0.len = 30 → w0 ∈ C04EvenLoops.loops30) ∧
        (w0.len = 32 → w0 ∈ C04EvenLoops.loops32) ∧
        (w0.len = 34 → w0 ∈ C04EvenLoops.loops34) ∧
        (w0.len = 36 → w0 ∈ C04EvenLoops.loops36) := fun hw0 => by
      rcases mem_of_len hw0 with h | h | h | h | h | h | h | h | h | h | h | h | h
      · have := (hb12 _ h).1; refine ⟨fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb14 _ h).1; refine ⟨by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb16 _ h).1; refine ⟨by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb18 _ h).1; refine ⟨by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb20 _ h).1; refine ⟨by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb22 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb24 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb26 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega, by omega⟩
      · have := (hb28 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega, by omega⟩
      · have := (hb30 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega, by omega⟩
      · have := (hb32 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega, by omega⟩
      · have := (hb34 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h, by omega⟩
      · have := (hb36 _ h).1; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 0 none) hheads; simpa using this) hb12 (fun w hw => (hcases hw).1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 1 none) hheads; simpa using this) hb14 (fun w hw => (hcases hw).2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 2 none) hheads; simpa using this) hb16 (fun w hw => (hcases hw).2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 3 none) hheads; simpa using this) hb18 (fun w hw => (hcases hw).2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 4 none) hheads; simpa using this) hb20 (fun w hw => (hcases hw).2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 5 none) hheads; simpa using this) hb22 (fun w hw => (hcases hw).2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 6 none) hheads; simpa using this) hb24 (fun w hw => (hcases hw).2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 7 none) hheads; simpa using this) hb26 (fun w hw => (hcases hw).2.2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 8 none) hheads; simpa using this) hb28 (fun w hw => (hcases hw).2.2.2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 9 none) hheads; simpa using this) hb30 (fun w hw => (hcases hw).2.2.2.2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 10 none) hheads; simpa using this) hb32 (fun w hw => (hcases hw).2.2.2.2.2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 11 none) hheads; simpa using this) hb34 (fun w hw => (hcases hw).2.2.2.2.2.2.2.2.2.2.2.1)
    · exact mkCase (fun w hw => by unfold C04EvenLoops.loopsAll333; simp [hw])
        (by have := congrArg (fun l => l.getD 12 none) hheads; simpa using this) hb36 (fun w hw => (hcases hw).2.2.2.2.2.2.2.2.2.2.2.2)
  · intro L hL w hw hlen
    rcases List.mem_map.mp hw with ⟨w0, hw0, rfl⟩
    change w0.len = L at hlen
    have mem_of_len : w0 ∈ C04EvenLoops.loops12 ∨ w0 ∈ C04EvenLoops.loops14 ∨
        w0 ∈ C04EvenLoops.loops16 ∨ w0 ∈ C04EvenLoops.loops18 ∨ w0 ∈ C04EvenLoops.loops20 ∨
        w0 ∈ C04EvenLoops.loops22 ∨ w0 ∈ C04EvenLoops.loops24 ∨ w0 ∈ C04EvenLoops.loops26 ∨
        w0 ∈ C04EvenLoops.loops28 ∨ w0 ∈ C04EvenLoops.loops30 ∨ w0 ∈ C04EvenLoops.loops32 ∨
        w0 ∈ C04EvenLoops.loops34 ∨ w0 ∈ C04EvenLoops.loops36 := by
      unfold C04EvenLoops.loopsAll333 at hw0
      simp only [List.mem_append, or_assoc] at hw0
      exact hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · have hwL : w0 ∈ C04EvenLoops.loops12 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exact h
        · exfalso; have := (hb14 _ h).1; omega
        · exfalso; have := (hb16 _ h).1; omega
        · exfalso; have := (hb18 _ h).1; omega
        · exfalso; have := (hb20 _ h).1; omega
        · exfalso; have := (hb22 _ h).1; omega
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr12 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb12 u0 hu0).1, hsh⟩
    · have hwL : w0 ∈ C04EvenLoops.loops14 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := (hb12 _ h).1; omega
        · exact h
        · exfalso; have := (hb16 _ h).1; omega
        · exfalso; have := (hb18 _ h).1; omega
        · exfalso; have := (hb20 _ h).1; omega
        · exfalso; have := (hb22 _ h).1; omega
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr14 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb14 u0 hu0).1, hsh⟩
    · have hwL : w0 ∈ C04EvenLoops.loops16 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := (hb12 _ h).1; omega
        · exfalso; have := (hb14 _ h).1; omega
        · exact h
        · exfalso; have := (hb18 _ h).1; omega
        · exfalso; have := (hb20 _ h).1; omega
        · exfalso; have := (hb22 _ h).1; omega
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr16 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb16 u0 hu0).1, hsh⟩
    · have hwL : w0 ∈ C04EvenLoops.loops18 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := (hb12 _ h).1; omega
        · exfalso; have := (hb14 _ h).1; omega
        · exfalso; have := (hb16 _ h).1; omega
        · exact h
        · exfalso; have := (hb20 _ h).1; omega
        · exfalso; have := (hb22 _ h).1; omega
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr18 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb18 u0 hu0).1, hsh⟩
    · have hwL : w0 ∈ C04EvenLoops.loops20 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := (hb12 _ h).1; omega
        · exfalso; have := (hb14 _ h).1; omega
        · exfalso; have := (hb16 _ h).1; omega
        · exfalso; have := (hb18 _ h).1; omega
        · exact h
        · exfalso; have := (hb22 _ h).1; omega
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr20 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb20 u0 hu0).1, hsh⟩
    · have hwL : w0 ∈ C04EvenLoops.loops22 := by
        rcases mem_of_len with h | h | h | h | h | h | h | h | h | h | h | h | h
        · exfalso; have := (hb12 _ h).1; omega
        · exfalso; have := (hb14 _ h).1; omega
        · exfalso; have := (hb16 _ h).1; omega
        · exfalso; have := (hb18 _ h).1; omega
        · exfalso; have := (hb20 _ h).1; omega
        · exact h
        · exfalso; have := (hb24 _ h).1; omega
        · exfalso; have := (hb26 _ h).1; omega
        · exfalso; have := (hb28 _ h).1; omega
        · exfalso; have := (hb30 _ h).1; omega
        · exfalso; have := (hb32 _ h).1; omega
        · exfalso; have := (hb34 _ h).1; omega
        · exfalso; have := (hb36 _ h).1; omega
      obtain ⟨u0, hu0, hsh⟩ := hr22 w0 hwL
      exact ⟨toChallengeWitness u0, List.mem_map_of_mem (by unfold C04EvenLoops.loopsAll333; simp [hu0]),
        (hb22 u0 hu0).1, hsh⟩

/-! ### 8. Sanity witnesses & unified paper theorem bundles (10 theorems) -/

theorem sanity_oddPart_24 : oddPart 24 = 3 := by
  rw [oddPart_eq]; exact C04EvenLoops.sanity_oddPart_24

theorem sanity_step_3_5 : step (3, 5) = (5, 7) := by
  rw [step_eq]; exact C04EvenLoops.sanity_step_3_5

theorem sanity_lucas_12 : lucas 12 = 322 := by
  rw [lucas_eq]; exact C04EvenLoops.sanity_lucas_12

theorem sanity_denomD_k12 : denomD k12 = 1 := by
  rw [denomD_eq, k12_eq]; exact C04EvenLoops.sanity_denomD_k12

theorem main_four_small_loops :
    IsPrimitiveCycle 1 (1, 1) ∧
      IsPrimitiveCycle 2 (1, 3) ∧
      IsPrimitiveCycle 54 (109, 615) ∧
      IsPrimitiveCycle 29 (2199, 6667) :=
  ⟨small_loop_1.1, small_loop_2.1, small_loop_54.1, small_loop_29.1⟩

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
  have h3 : 3 ≤ ks.length := by rcases hodd with ⟨m, hm⟩; omega
  exact ⟨unimodular_criterion_odd h3 hodd hval hprim huni,
    fun hfix => unimodular_odd_neg_rat_fixed_point h3 hodd huni hfix,
    fun hcyc => unimodular_odd_no_pos_cycle h3 hodd huni hcyc⟩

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
  exact ⟨eleven_dvd_two_pow_add_seven h10, eleven_mul_mirrorParam h10, mirror_five_cycle h11 h10⟩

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
   ⟨indepSet_12_exact_sum.1, indepSet_12_exact_sum.2.1, indepSet_12_exact_sum.2.2.1⟩,
   by decide,
   fun {_} hev h2 h10 {_} hlen hval => no_unimodular_even_le_10 hev h2 h10 hlen hval,
   ⟨reversal_twin_12_cycle.1, reversal_twin_12_cycle.2.1, reversal_twin_12_cycle.2.2.1,
    reversal_twin_12_cycle.2.2.2.1, reversal_twin_12_cycle.2.2.2.2.1,
    reversal_twin_12_cycle.2.2.2.2.2.1, reversal_twin_12_cycle.2.2.2.2.2.2.1,
    reversal_twin_12_cycle.2.2.2.2.2.2.2,
    orbits_disjoint_of_ne_min_or_len smallest_12_cycle.1 smallest_12_cycle.2.2.2.2.2.2
      reversal_twin_12_cycle.1 reversal_twin_12_cycle.2.2.2.2.2.2.2 (Or.inr (by decide))⟩,
   fun {_} hcyc huni => unimodular_cycles_L12_exact hcyc huni⟩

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
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1)) :=
  ⟨exists_333_pairwise_disjoint_unimodular_cycles,
   fun hev h12 h36 => exists_primitive_unimodular_cycle_even_12_to_36 hev h12 h36,
   headline_L36_cycle⟩

end C04EvenLoopsChallenge
