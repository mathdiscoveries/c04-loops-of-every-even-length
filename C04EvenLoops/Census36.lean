/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Witness12AndSmall
public import C04EvenLoops.Census36Data

import Mathlib.Tactic

/-!
# Proposition 5: Pure-Kernel Verification of 333 Archived Even-Length Cycles (`L = 12..36`)

Verifies in **100% pure-kernel Lean 4** (standard axioms only, default kernel options):

1. **Every one of the 333 archived loops (`loopsAll333`) across `L = 12, 14, ..., 36`:**
   - Exact length `L ∈ {12, 14, ..., 36}` (even), exact halving sum `S`, exact halving pattern `ks`,
   - Primitive cycle of `T_{+1}` (`IsPrimitiveCycle L (a, b)`),
   - Unimodular (`IsUnimodular ks`, `denomD ks = 1`) and Jensen floor `3 ^ L < 2 ^ S`,
   - Exact minimum orbit element `a` (`∀ j < L, a ≤ (step^[j] (a, b)).1`).
2. **Global pairwise orbit disjointness (`all_333_loops_pairwise_disjoint`):**
   - All 333 archived loops lie on pairwise disjoint orbits of `T_{+1}` (proved via strict lexicographic
     ordering on `(L, min_term)` and orbit invariance of minimal period and minimum term).
3. **Existence for every even length `12 ≤ L ≤ 36` (`exists_primitive_unimodular_cycle_even_12_to_36`),**
   exact per-length verified counts `[2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]`,
   exact per-length minimum elements, and standalone headline `L = 36` theorem
   (`headline_L36_cycle`: least pair `(1460685166063904419, 2328020849736368435)`, `S = 59, D = 1`).
4. **Reversal closure for all 308 loops at `L ∈ {12, 14, 16, 18, 20, 22}` (`reversal_closure_12_to_22`):**
   - For every `w ∈ loopsL`, there exists `u ∈ loopsL` with `IsCyclicShift w.ks.reverse u.ks`.
5. **Exact classification of all 16 small length-2 patterns `(k₁, k₂) ∈ {1..4}^2`**
   (`length2_small_patterns_classification`): only `(1, 3), (2, 2), (3, 1)` produce `T_{+1}` cycles.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### 1. Orbit Disjointness & Reflected Witness Checker -/

/-- Two states lie on the same forward orbit of `T_{+1}`. -/
def SameOrbit (p₁ p₂ : ℕ × ℕ) : Prop :=
  ∃ r : ℕ, step^[r] p₁ = p₂

theorem step_iterate_mod_of_cycle {L : ℕ} {p : ℕ × ℕ} (hcyc : IsCycle L p) (n : ℕ) :
    step^[n % L] p = step^[n] p := by
  have hfix : step^[L] p = p := hcyc.2.2
  have hdiv := Nat.div_add_mod n L
  have hper : ∀ q, step^[L * q] p = p := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hfix]
  conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hper]

/-- Two primitive cycles of `T_{+1}` with distinct minimal periods OR distinct minimum elements
lie on completely disjoint orbits. -/
theorem orbits_disjoint_of_ne_min_or_len {L₁ L₂ : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h1 : IsPrimitiveCycle L₁ p₁) (hm1 : ∀ j < L₁, p₁.1 ≤ (step^[j] p₁).1)
    (h2 : IsPrimitiveCycle L₂ p₂) (hm2 : ∀ j < L₂, p₂.1 ≤ (step^[j] p₂).1)
    (hne : L₁ ≠ L₂ ∨ p₁.1 ≠ p₂.1) : ¬ SameOrbit p₁ p₂ := by
  rintro ⟨r, hr⟩
  have hL1_pos : 0 < L₁ := h1.1.1
  have hL2_pos : 0 < L₂ := h2.1.1
  have hc1 : step^[L₁] p₁ = p₁ := h1.1.2.2
  have hc2 : step^[L₂] p₂ = p₂ := h2.1.2.2
  have hper1_p2 : step^[L₁] p₂ = p₂ := by
    rw [← hr, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc1]
  have hL2_le_L1 : L₂ ≤ L₁ := by
    by_contra hlt
    exact h2.2 L₁ hL1_pos (by omega) hper1_p2
  let r' : ℕ := L₁ - r % L₁
  have hr'_eq : step^[r'] p₂ = p₁ := by
    have hmod := step_iterate_mod_of_cycle h1.1 r
    rw [← hr, ← hmod, ← Function.iterate_add_apply]
    have hsum : r' + r % L₁ = L₁ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt r hL1_pos))
    rw [hsum]
    exact hc1
  have hper2_p1 : step^[L₂] p₁ = p₁ := by
    rw [← hr'_eq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc2]
  have hL1_le_L2 : L₁ ≤ L₂ := by
    by_contra hlt
    exact h1.2 L₂ hL2_pos (by omega) hper2_p1
  have hL_eq : L₁ = L₂ := le_antisymm hL1_le_L2 hL2_le_L1
  have hle1 : p₁.1 ≤ p₂.1 := by
    have hmod := step_iterate_mod_of_cycle h1.1 r
    have h := hm1 (r % L₁) (Nat.mod_lt r hL1_pos)
    rw [hmod, hr] at h
    exact h
  have hle2 : p₂.1 ≤ p₁.1 := by
    have hmod := step_iterate_mod_of_cycle h2.1 r'
    have h := hm2 (r' % L₂) (Nat.mod_lt r' hL2_pos)
    rw [hmod, hr'_eq] at h
    exact h
  have ha_eq : p₁.1 = p₂.1 := le_antisymm hle1 hle2
  rcases hne with hneL | hneA
  · exact hneL hL_eq
  · exact hneA ha_eq

/-- Mathematical specification satisfied by every verified unimodular cycle witness. -/
def IsVerifiedUnimodularLoop (w : LoopWitness) : Prop :=
  Even w.len ∧ 12 ≤ w.len ∧ w.len ≤ 36 ∧
    w.ks.length = w.len ∧ w.ks.sum = w.sum ∧
    IsPrimitiveCycle w.len (w.a, w.b) ∧
    halvingPatternOf true (w.a, w.b) w.len = w.ks ∧
    IsUnimodular w.ks ∧ denomD w.ks = 1 ∧
    3 ^ w.len < 2 ^ w.sum ∧
    (∀ j < w.len, w.a ≤ (step^[j] (w.a, w.b)).1)

/-- Pure-kernel Boolean checker for a `LoopWitness` record. -/
def checkLoopWitness (w : LoopWitness) : Bool :=
  (w.len % 2 == 0) &&
  (12 ≤ w.len) &&
  (w.len ≤ 36) &&
  (w.ks.length == w.len) &&
  (w.ks.sum == w.sum) &&
  isUnimodularBool w.ks &&
  checkCycleWithMinBool true w.a w.a w.b w.ks

theorem checkLoopWitness_sound {w : LoopWitness} (h : checkLoopWitness w = true) :
    IsVerifiedUnimodularLoop w := by
  simp only [checkLoopWitness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hev_mod, h12⟩, h36⟩, hlen⟩, hsum⟩, huniB⟩, hcycB⟩
  have hev : Even w.len := Nat.even_iff.mpr hev_mod
  have huni : IsUnimodular w.ks := (isUnimodularBool_iff w.ks).mp huniB
  obtain ⟨hprim, hpat, hmin⟩ := checkCycleWithMinBool_sound hcycB
  rw [hlen] at hprim hpat hmin
  have hD : denomD w.ks = 1 := by
    rw [(isUnimodular_iff_denomD w.ks).mp huni, hlen, Even.neg_one_pow hev]
  have hjensen : 3 ^ w.len < 2 ^ w.sum := by
    have hj := two_pow_sum_gt_three_pow hprim.1
    rw [hpat, hsum] at hj
    exact hj
  exact ⟨hev, h12, h36, hlen, hsum, hprim, hpat, huni, hD, hjensen, hmin⟩

/-- Strict lexicographic order on `(len, a)`. -/
def witnessLexLt (w₁ w₂ : LoopWitness) : Prop :=
  w₁.len < w₂.len ∨ (w₁.len = w₂.len ∧ w₁.a < w₂.a)

/-- Boolean decision procedure for `witnessLexLt`. -/
def lexLtBool (w₁ w₂ : LoopWitness) : Bool :=
  (w₁.len < w₂.len) || (w₁.len == w₂.len && w₁.a < w₂.a)

theorem lexLtBool_iff (w₁ w₂ : LoopWitness) : lexLtBool w₁ w₂ = true ↔ witnessLexLt w₁ w₂ := by
  simp [lexLtBool, witnessLexLt]

theorem witnessLexLt_trans {w₁ w₂ w₃ : LoopWitness}
    (h12 : witnessLexLt w₁ w₂) (h23 : witnessLexLt w₂ w₃) : witnessLexLt w₁ w₃ := by
  rcases h12 with hL12 | ⟨hL12, hA12⟩ <;> rcases h23 with hL23 | ⟨hL23, hA23⟩
  · exact Or.inl (lt_trans hL12 hL23)
  · exact Or.inl (hL23 ▸ hL12)
  · exact Or.inl (hL12.symm ▸ hL23)
  · exact Or.inr ⟨hL12.trans hL23, lt_trans hA12 hA23⟩

/-- Linear-time Boolean check that a list of witnesses is strictly sorted by `(len, a)`. -/
def isLexSorted : List LoopWitness → Bool
  | [] => true
  | [_] => true
  | w₁ :: w₂ :: rest => lexLtBool w₁ w₂ && isLexSorted (w₂ :: rest)

/-- Check strict lexicographic ordering across the boundary of two consecutive lists. -/
def isLexSortedBoundary (l₁ l₂ : List LoopWitness) : Bool :=
  match l₁.getLast?, l₂.head? with
  | some a, some b => lexLtBool a b
  | _, _ => true

theorem isLexSorted_append : ∀ (l₁ l₂ : List LoopWitness),
    isLexSorted l₁ = true → isLexSorted l₂ = true →
    isLexSortedBoundary l₁ l₂ = true → isLexSorted (l₁ ++ l₂) = true
  | [], _, _, h2, _ => h2
  | [_], [], _, _, _ => rfl
  | [a], b :: r2, _, h2, hb => by
    simp only [isLexSortedBoundary, List.getLast?_singleton, List.head?_cons] at hb
    simp [isLexSorted, hb, h2]
  | a :: b :: r1, l2, h1, h2, hb => by
    simp only [isLexSorted, Bool.and_eq_true] at h1
    have hb' : isLexSortedBoundary (b :: r1) l2 = true := by
      simpa [isLexSortedBoundary, List.getLast?_cons_cons] using hb
    have htail := isLexSorted_append (b :: r1) l2 h1.2 h2 hb'
    simp only [List.cons_append, isLexSorted, Bool.and_eq_true]
    exact ⟨h1.1, htail⟩

/-- Low-depth chunked sortedness checker for a list of nonempty witness chunks. -/
def checkLexChunks : List (List LoopWitness) → Bool
  | [] => true
  | [c] => !c.isEmpty && isLexSorted c
  | c₁ :: c₂ :: rest =>
    !c₁.isEmpty && isLexSorted c₁ && isLexSortedBoundary c₁ c₂ && checkLexChunks (c₂ :: rest)

theorem checkLexChunks_sound : ∀ cs : List (List LoopWitness),
    checkLexChunks cs = true → isLexSorted cs.flatten = true
  | [], _ => rfl
  | [c], h => by
    simp only [checkLexChunks, Bool.and_eq_true, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h ⊢
    exact h.2
  | c₁ :: c₂ :: rest, h => by
    simp only [checkLexChunks, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨_, hs1⟩, hbd⟩, hrest⟩
    have hc2_ne : c₂ ≠ [] := by
      cases rest with
      | nil =>
        simp only [checkLexChunks, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hrest
        exact hrest.1
      | cons _ _ =>
        simp only [checkLexChunks, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff] at hrest
        exact hrest.1.1.1
    have htail : isLexSorted (c₂ :: rest).flatten = true := checkLexChunks_sound (c₂ :: rest) hrest
    have hhead : ((c₂ :: rest).flatten).head? = c₂.head? := by
      cases c₂ with
      | nil => exact absurd rfl hc2_ne
      | cons x xs => rfl
    have hbd' : isLexSortedBoundary c₁ (c₂ :: rest).flatten = true := by
      unfold isLexSortedBoundary
      rw [hhead]
      exact hbd
    exact isLexSorted_append c₁ (c₂ :: rest).flatten hs1 htail hbd'

theorem isLexSorted_pairwise :
    ∀ ws : List LoopWitness, isLexSorted ws = true → ws.Pairwise witnessLexLt
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | w₁ :: w₂ :: rest, h => by
    simp only [isLexSorted, Bool.and_eq_true] at h
    rcases h with ⟨h12B, hrest⟩
    have ih := isLexSorted_pairwise (w₂ :: rest) hrest
    have ih' := List.pairwise_cons.mp ih
    have hlt12 : witnessLexLt w₁ w₂ := (lexLtBool_iff w₁ w₂).mp h12B
    rw [List.pairwise_cons]
    refine ⟨fun u hu => ?_, ih⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hlt12
    · exact witnessLexLt_trans hlt12 (ih'.1 u hmem)

/-! ### 2. Pure-Kernel Verification of the 333 Archived Loops (Chunked for Low Kernel Depth) -/

/-- All 41 ≤10-element chunks partitioning `loopsAll333` in exact order. -/
def chunksAll333 : List (List LoopWitness) :=
  [loops12, loops14,
   loops16_1, loops16_2, loops16_3,
   loops18_1, loops18_2, loops18_3, loops18_4, loops18_5, loops18_6,
   loops20_1, loops20_2, loops20_3, loops20_4, loops20_5,
   loops22_1, loops22_2, loops22_3, loops22_4, loops22_5, loops22_6,
   loops22_7, loops22_8, loops22_9, loops22_10, loops22_11, loops22_12,
   loops22_13, loops22_14, loops22_15, loops22_16, loops22_17, loops22_18,
   loops24, loops26, loops28, loops30, loops32, loops34, loops36]

theorem chunksAll333_flatten : chunksAll333.flatten = loopsAll333 := by
  simp only [chunksAll333, List.flatten_cons, List.flatten_nil, List.append_nil,
    loopsAll333, loops16, loops18, loops20, loops22, List.append_assoc]

private theorem check_loops12 : loops12.all checkLoopWitness = true := by decide
private theorem check_loops14 : loops14.all checkLoopWitness = true := by decide
private theorem check_loops16_1 : loops16_1.all checkLoopWitness = true := by decide
private theorem check_loops16_2 : loops16_2.all checkLoopWitness = true := by decide
private theorem check_loops16_3 : loops16_3.all checkLoopWitness = true := by decide
private theorem check_loops18_1 : loops18_1.all checkLoopWitness = true := by decide
private theorem check_loops18_2 : loops18_2.all checkLoopWitness = true := by decide
private theorem check_loops18_3 : loops18_3.all checkLoopWitness = true := by decide
private theorem check_loops18_4 : loops18_4.all checkLoopWitness = true := by decide
private theorem check_loops18_5 : loops18_5.all checkLoopWitness = true := by decide
private theorem check_loops18_6 : loops18_6.all checkLoopWitness = true := by decide
private theorem check_loops20_1 : loops20_1.all checkLoopWitness = true := by decide
private theorem check_loops20_2 : loops20_2.all checkLoopWitness = true := by decide
private theorem check_loops20_3 : loops20_3.all checkLoopWitness = true := by decide
private theorem check_loops20_4 : loops20_4.all checkLoopWitness = true := by decide
private theorem check_loops20_5 : loops20_5.all checkLoopWitness = true := by decide
private theorem check_loops22_1 : loops22_1.all checkLoopWitness = true := by decide
private theorem check_loops22_2 : loops22_2.all checkLoopWitness = true := by decide
private theorem check_loops22_3 : loops22_3.all checkLoopWitness = true := by decide
private theorem check_loops22_4 : loops22_4.all checkLoopWitness = true := by decide
private theorem check_loops22_5 : loops22_5.all checkLoopWitness = true := by decide
private theorem check_loops22_6 : loops22_6.all checkLoopWitness = true := by decide
private theorem check_loops22_7 : loops22_7.all checkLoopWitness = true := by decide
private theorem check_loops22_8 : loops22_8.all checkLoopWitness = true := by decide
private theorem check_loops22_9 : loops22_9.all checkLoopWitness = true := by decide
private theorem check_loops22_10 : loops22_10.all checkLoopWitness = true := by decide
private theorem check_loops22_11 : loops22_11.all checkLoopWitness = true := by decide
private theorem check_loops22_12 : loops22_12.all checkLoopWitness = true := by decide
private theorem check_loops22_13 : loops22_13.all checkLoopWitness = true := by decide
private theorem check_loops22_14 : loops22_14.all checkLoopWitness = true := by decide
private theorem check_loops22_15 : loops22_15.all checkLoopWitness = true := by decide
private theorem check_loops22_16 : loops22_16.all checkLoopWitness = true := by decide
private theorem check_loops22_17 : loops22_17.all checkLoopWitness = true := by decide
private theorem check_loops22_18 : loops22_18.all checkLoopWitness = true := by decide
private theorem check_loops24 : loops24.all checkLoopWitness = true := by decide
private theorem check_loops26 : loops26.all checkLoopWitness = true := by decide
private theorem check_loops28 : loops28.all checkLoopWitness = true := by decide
private theorem check_loops30 : loops30.all checkLoopWitness = true := by decide
private theorem check_loops32 : loops32.all checkLoopWitness = true := by decide
private theorem check_loops34 : loops34.all checkLoopWitness = true := by decide
private theorem check_loops36 : loops36.all checkLoopWitness = true := by decide

theorem check_loopsAll333_bool : loopsAll333.all checkLoopWitness = true := by
  have h16 : loops16.all checkLoopWitness = true := by
    simp only [loops16, List.all_append, check_loops16_1, check_loops16_2, check_loops16_3,
      Bool.and_self]
  have h18 : loops18.all checkLoopWitness = true := by
    simp only [loops18, List.all_append, check_loops18_1, check_loops18_2, check_loops18_3,
      check_loops18_4, check_loops18_5, check_loops18_6, Bool.and_self]
  have h20 : loops20.all checkLoopWitness = true := by
    simp only [loops20, List.all_append, check_loops20_1, check_loops20_2, check_loops20_3,
      check_loops20_4, check_loops20_5, Bool.and_self]
  have h22 : loops22.all checkLoopWitness = true := by
    simp only [loops22, List.all_append, check_loops22_1, check_loops22_2, check_loops22_3,
      check_loops22_4, check_loops22_5, check_loops22_6, check_loops22_7, check_loops22_8,
      check_loops22_9, check_loops22_10, check_loops22_11, check_loops22_12, check_loops22_13,
      check_loops22_14, check_loops22_15, check_loops22_16, check_loops22_17, check_loops22_18,
      Bool.and_self]
  simp only [loopsAll333, List.all_append, check_loops12, check_loops14, h16, h18, h20, h22,
    check_loops24, check_loops26, check_loops28, check_loops30, check_loops32, check_loops34,
    check_loops36, Bool.and_self]

theorem loopsAll333_length : loopsAll333.length = 333 := by
  rw [← chunksAll333_flatten, List.length_flatten]
  decide

/-- Every one of the 333 entries in `loopsAll333` is a verified primitive unimodular (`D = 1`)
even-length cycle of `T_{+1}` with exact minimum element `w.a` and `3 ^ w.len < 2 ^ w.sum`. -/
theorem all_333_loops_verified :
    loopsAll333.length = 333 ∧ ∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w := by
  refine ⟨loopsAll333_length, fun w hw => ?_⟩
  exact checkLoopWitness_sound (List.all_eq_true.mp check_loopsAll333_bool w hw)

/-- All 333 archived verified loops in `loopsAll333` lie on pairwise disjoint orbits of `T_{+1}`. -/
theorem all_333_loops_pairwise_disjoint :
    loopsAll333.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b)) := by
  have hchunks : checkLexChunks chunksAll333 = true := by decide
  have hsort : isLexSorted loopsAll333 = true := by
    rw [← chunksAll333_flatten]
    exact checkLexChunks_sound chunksAll333 hchunks
  have hlex : loopsAll333.Pairwise witnessLexLt := isLexSorted_pairwise loopsAll333 hsort
  have hver : ∀ w ∈ loopsAll333, IsVerifiedUnimodularLoop w := all_333_loops_verified.2
  have himp : ∀ (ws : List LoopWitness),
      (∀ w ∈ ws, IsVerifiedUnimodularLoop w) →
      ws.Pairwise witnessLexLt →
      ws.Pairwise (fun w₁ w₂ => ¬ SameOrbit (w₁.a, w₁.b) (w₂.a, w₂.b)) := by
    intro ws
    induction ws with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons w rest ih =>
      intro hmem hpw
      rw [List.pairwise_cons] at hpw ⊢
      have hw := hmem w List.mem_cons_self
      refine ⟨fun u hu => ?_, ih (fun x hx => hmem x (List.mem_cons_of_mem w hx)) hpw.2⟩
      have hu_ver := hmem u (List.mem_cons_of_mem w hu)
      have hne : w.len ≠ u.len ∨ w.a ≠ u.a := by
        rcases hpw.1 u hu with hL | ⟨_, hA⟩
        · exact Or.inl (Nat.ne_of_lt hL)
        · exact Or.inr (Nat.ne_of_lt hA)
      exact orbits_disjoint_of_ne_min_or_len hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2
        hu_ver.2.2.2.2.2.1 hu_ver.2.2.2.2.2.2.2.2.2.2 hne
  exact himp loopsAll333 hver hlex

/-! ### 3. Existence for Every Even `12 ≤ L ≤ 36`, Per-Length Table, and `L = 36` Headline -/

/-- **Proposition 5 (Existence Across Every Even Length `12 ≤ L ≤ 36`):**
For every even integer `L` with `12 ≤ L ≤ 36`, `T_{+1}` admits a primitive unimodular (`D = 1`)
cycle of exact minimal period `L`. -/
theorem exists_primitive_unimodular_cycle_even_12_to_36 {L : ℕ}
    (hev : Even L) (h12 : 12 ≤ L) (h36 : L ≤ 36) :
    ∃ a b : ℕ, ∃ ks : List ℕ,
      ks.length = L ∧
      IsPrimitiveCycle L (a, b) ∧
      halvingPatternOf true (a, b) L = ks ∧
      IsUnimodular ks ∧
      denomD ks = 1 := by
  have pick : ∀ (w : LoopWitness), w ∈ loopsAll333 → w.len = L →
      ∃ a b : ℕ, ∃ ks : List ℕ,
        ks.length = L ∧ IsPrimitiveCycle L (a, b) ∧
        halvingPatternOf true (a, b) L = ks ∧ IsUnimodular ks ∧ denomD ks = 1 := by
    intro w hmem hlen
    have hv := all_333_loops_verified.2 w hmem
    unfold IsVerifiedUnimodularLoop at hv
    rw [hlen] at hv
    exact ⟨w.a, w.b, w.ks, hv.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩
  rcases hev with ⟨m, rfl⟩
  have hm : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pick (loops12[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops14[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops16_1[0]) (by unfold loopsAll333 loops16; simp) rfl
  · exact pick (loops18_1[0]) (by unfold loopsAll333 loops18; simp) rfl
  · exact pick (loops20_1[0]) (by unfold loopsAll333 loops20; simp) rfl
  · exact pick (loops22_1[0]) (by unfold loopsAll333 loops22; simp) rfl
  · exact pick (loops24[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops26[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops28[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops30[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops32[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops34[0]) (by unfold loopsAll333; simp) rfl
  · exact pick (loops36[0]) (by unfold loopsAll333; simp) rfl

/-- Exact halving pattern `k_36` of the headline length-36 cycle. -/
def k36 : List ℕ :=
  [1, 1, 2, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 1, 2, 1, 1, 2,
   1, 1, 1, 2, 2, 1, 1, 2, 3, 2, 1, 3, 1, 4, 3, 2, 2, 1]

/-- **Proposition 5 (Headline `L = 36` Witness):**
Starting from `(1,460,685,166,063,904,419, 2,328,020,849,736,368,435)`, `T_{+1}` traces a
primitive unimodular 36-cycle with pattern `k36`, `S = 59`, `D = 1`, `3^36 < 2^59`, and
minimum element `1,460,685,166,063,904,419`. -/
theorem headline_L36_cycle :
    IsPrimitiveCycle 36 (1460685166063904419, 2328020849736368435) ∧
      halvingPatternOf true (1460685166063904419, 2328020849736368435) 36 = k36 ∧
      k36.sum = 59 ∧
      IsUnimodular k36 ∧
      denomD k36 = 1 ∧
      3 ^ 36 < 2 ^ 59 ∧
      (∀ j < 36, 1460685166063904419 ≤ (step^[j] (1460685166063904419, 2328020849736368435)).1) := by
  have hv := checkLoopWitness_sound (List.all_eq_true.mp check_loops36 loops36[0] (by simp))
  have hw : loops36[0] =
      ⟨36, 59, 1460685166063904419, 2328020849736368435, k36⟩ := rfl
  rw [hw] at hv
  dsimp only [IsVerifiedUnimodularLoop] at hv
  exact ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2⟩

theorem loops22_length : loops22.length = 172 := by
  simp only [loops22, List.length_append]
  decide

/-- Exact per-length archived loop counts `[2, 6, 30, 52, 46, 172, 4, 3, 2, 1, 10, 4, 1]`
and bucket head coordinates matching Table 1 (attained archive minima are proved in
`paper_prop5_census_36`). -/
theorem table1_verified_counts_and_mins :
    ([loops12.length, loops14.length, loops16.length, loops18.length, loops20.length,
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
       some 1460685166063904419]) := by
  refine ⟨?_, ?_⟩
  · rw [loops22_length]
    decide
  · have h22 : loops22.head?.map (·.a) = some 62398364703 := by
      simp only [loops22]
      rfl
    rw [h22]
    decide

/-! ### 4. Reversal Closure of the 308 Archived Cycles (`L = 12..22`) -/

/-- Check explicit `(partnerIdx, rotShift)` reversal witnesses against a bucket `ws`. -/
def checkRevPartnersAux (ws : List LoopWitness) : List LoopWitness → List (ℕ × ℕ) → Bool
  | [], [] => true
  | w :: rest, (idx, rot) :: rrest =>
    match ws[idx]? with
    | none => false
    | some u =>
      (rot < w.ks.length) &&
      (w.ks.reverse.rotate rot == u.ks) &&
      checkRevPartnersAux ws rest rrest
  | _, _ => false

theorem checkRevPartnersAux_sound (ws : List LoopWitness) :
    ∀ (cur : List LoopWitness) (wits : List (ℕ × ℕ)),
      checkRevPartnersAux ws cur wits = true →
      ∀ w ∈ cur, ∃ u ∈ ws, IsCyclicShift w.ks.reverse u.ks
  | [], [], _, _, hw => by simp at hw
  | [], _ :: _, h, _, _ => by simp [checkRevPartnersAux] at h
  | _ :: _, [], h, _, _ => by simp [checkRevPartnersAux] at h
  | w :: rest, (idx, rot) :: rrest, h, x, hx => by
    unfold checkRevPartnersAux at h
    cases hget : ws[idx]? with
    | none => simp [hget] at h
    | some u =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨hrot, heq⟩, htail⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨u, List.mem_of_getElem? hget, ⟨rot, by simpa using hrot, heq⟩⟩
      · exact checkRevPartnersAux_sound ws rest rrest htail x hmem

/-- Constant-depth chunk dispatcher for `loops22` (lookup depth `≤ 10`). -/
def getLoops22Chunk : ℕ → List LoopWitness
  | 0 => loops22_1 | 1 => loops22_2 | 2 => loops22_3 | 3 => loops22_4
  | 4 => loops22_5 | 5 => loops22_6 | 6 => loops22_7 | 7 => loops22_8
  | 8 => loops22_9 | 9 => loops22_10 | 10 => loops22_11 | 11 => loops22_12
  | 12 => loops22_13 | 13 => loops22_14 | 14 => loops22_15 | 15 => loops22_16
  | 16 => loops22_17 | 17 => loops22_18 | _ => []

theorem mem_loops22_of_getLoops22Chunk {cidx : ℕ} {u : LoopWitness}
    (hu : u ∈ getLoops22Chunk cidx) : u ∈ loops22 := by
  match cidx with
  | 0 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 1 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 2 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 3 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 4 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 5 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 6 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 7 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 8 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 9 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 10 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 11 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 12 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 13 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 14 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 15 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 16 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | 17 => simp [loops22, getLoops22Chunk] at hu ⊢; tauto
  | _ + 18 => simp [getLoops22Chunk] at hu

/-- Chunked reversal-partner verifier for `loops22` using `(chunkIdx, localIdx, rot)`. -/
def checkRev22Chunk : List LoopWitness → List (ℕ × ℕ × ℕ) → Bool
  | [], [] => true
  | w :: rest, (cidx, lidx, rot) :: rrest =>
    match (getLoops22Chunk cidx)[lidx]? with
    | none => false
    | some u =>
      (rot < w.ks.length) &&
      (w.ks.reverse.rotate rot == u.ks) &&
      checkRev22Chunk rest rrest
  | _, _ => false

theorem checkRev22Chunk_sound :
    ∀ (cur : List LoopWitness) (wits : List (ℕ × ℕ × ℕ)),
      checkRev22Chunk cur wits = true →
      ∀ w ∈ cur, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks
  | [], [], _, _, hw => by simp at hw
  | [], _ :: _, h, _, _ => by simp [checkRev22Chunk] at h
  | _ :: _, [], h, _, _ => by simp [checkRev22Chunk] at h
  | w :: rest, (cidx, lidx, rot) :: rrest, h, x, hx => by
    unfold checkRev22Chunk at h
    cases hget : (getLoops22Chunk cidx)[lidx]? with
    | none => simp [hget] at h
    | some u =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨hrot, heq⟩, htail⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨u, mem_loops22_of_getLoops22Chunk (List.mem_of_getElem? hget),
          ⟨rot, by simpa using hrot, heq⟩⟩
      · exact checkRev22Chunk_sound rest rrest htail x hmem

private theorem check_rev12 : checkRevPartnersAux loops12 loops12 revWitness12 = true := by decide
private theorem check_rev14 : checkRevPartnersAux loops14 loops14 revWitness14 = true := by decide
private theorem check_rev16 : checkRevPartnersAux loops16 loops16 revWitness16 = true := by decide
private theorem check_rev18 : checkRevPartnersAux loops18 loops18 revWitness18 = true := by decide
private theorem check_rev20 : checkRevPartnersAux loops20 loops20 revWitness20 = true := by decide
private theorem check_rev22_1 : checkRev22Chunk loops22_1 revWitness22_1 = true := by decide
private theorem check_rev22_2 : checkRev22Chunk loops22_2 revWitness22_2 = true := by decide
private theorem check_rev22_3 : checkRev22Chunk loops22_3 revWitness22_3 = true := by decide
private theorem check_rev22_4 : checkRev22Chunk loops22_4 revWitness22_4 = true := by decide
private theorem check_rev22_5 : checkRev22Chunk loops22_5 revWitness22_5 = true := by decide
private theorem check_rev22_6 : checkRev22Chunk loops22_6 revWitness22_6 = true := by decide
private theorem check_rev22_7 : checkRev22Chunk loops22_7 revWitness22_7 = true := by decide
private theorem check_rev22_8 : checkRev22Chunk loops22_8 revWitness22_8 = true := by decide
private theorem check_rev22_9 : checkRev22Chunk loops22_9 revWitness22_9 = true := by decide
private theorem check_rev22_10 : checkRev22Chunk loops22_10 revWitness22_10 = true := by decide
private theorem check_rev22_11 : checkRev22Chunk loops22_11 revWitness22_11 = true := by decide
private theorem check_rev22_12 : checkRev22Chunk loops22_12 revWitness22_12 = true := by decide
private theorem check_rev22_13 : checkRev22Chunk loops22_13 revWitness22_13 = true := by decide
private theorem check_rev22_14 : checkRev22Chunk loops22_14 revWitness22_14 = true := by decide
private theorem check_rev22_15 : checkRev22Chunk loops22_15 revWitness22_15 = true := by decide
private theorem check_rev22_16 : checkRev22Chunk loops22_16 revWitness22_16 = true := by decide
private theorem check_rev22_17 : checkRev22Chunk loops22_17 revWitness22_17 = true := by decide
private theorem check_rev22_18 : checkRev22Chunk loops22_18 revWitness22_18 = true := by decide

/-- **Proposition 5 (Reversal Closure of the 308 Archived Cycles at `L = 12..22`):**
For every `L ∈ {12, 14, 16, 18, 20, 22}`, every archived unimodular loop `w ∈ loopsL` has its
pattern reversal cyclically equivalent to a loop `u ∈ loopsL`. -/
theorem reversal_closure_12_to_22 :
    (loops12.length + loops14.length + loops16.length + loops18.length +
      loops20.length + loops22.length = 308) ∧
    (∀ w ∈ loops12, ∃ u ∈ loops12, IsCyclicShift w.ks.reverse u.ks) ∧
    (∀ w ∈ loops14, ∃ u ∈ loops14, IsCyclicShift w.ks.reverse u.ks) ∧
    (∀ w ∈ loops16, ∃ u ∈ loops16, IsCyclicShift w.ks.reverse u.ks) ∧
    (∀ w ∈ loops18, ∃ u ∈ loops18, IsCyclicShift w.ks.reverse u.ks) ∧
    (∀ w ∈ loops20, ∃ u ∈ loops20, IsCyclicShift w.ks.reverse u.ks) ∧
    (∀ w ∈ loops22, ∃ u ∈ loops22, IsCyclicShift w.ks.reverse u.ks) := by
  refine ⟨by rw [loops22_length]; decide,
   checkRevPartnersAux_sound loops12 loops12 revWitness12 check_rev12,
   checkRevPartnersAux_sound loops14 loops14 revWitness14 check_rev14,
   checkRevPartnersAux_sound loops16 loops16 revWitness16 check_rev16,
   checkRevPartnersAux_sound loops18 loops18 revWitness18 check_rev18,
   checkRevPartnersAux_sound loops20 loops20 revWitness20 check_rev20, ?_⟩
  intro w hw
  simp only [loops22, List.mem_append] at hw
  rcases hw with (((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact checkRev22Chunk_sound _ _ check_rev22_1 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_2 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_3 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_4 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_5 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_6 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_7 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_8 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_9 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_10 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_11 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_12 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_13 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_14 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_15 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_16 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_17 w h
  · exact checkRev22Chunk_sound _ _ check_rev22_18 w h

/-! ### 5. Exact Classification of All 16 Small Length-2 Patterns `(k₁, k₂) ∈ {1..4}^2` -/

/-- Exact classification of all 16 length-2 patterns `(k₁, k₂) ∈ {1, 2, 3, 4}^2` (Section 2):
a pattern `[k₁, k₂]` realizes a `T_{+1}` cycle of length 2 iff `(k₁, k₂) ∈ {(1, 3), (2, 2), (3, 1)}`. -/
theorem length2_small_patterns_classification {k₁ k₂ : ℕ}
    (h1lo : 1 ≤ k₁) (h1hi : k₁ ≤ 4) (h2lo : 1 ≤ k₂) (h2hi : k₂ ≤ 4) :
    (∃ p : ℕ × ℕ, IsCycle 2 p ∧ halvingPatternOf true p 2 = [k₁, k₂]) ↔
      (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 2 ∧ k₂ = 2) ∨ (k₁ = 3 ∧ k₂ = 1) := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨_, ⟨ha, hb⟩, hfix⟩, hpat⟩
    have hst1 : step (a, b) = (b, (step (a, b)).2) := rfl
    have hfix' : step (step (a, b)) = (a, b) := hfix
    have hc_eq : (step (a, b)).2 = a := by
      have hfst := congrArg Prod.fst hfix'
      simpa [step] using hfst
    have hstep1 : step (a, b) = (b, a) := by
      rw [hst1, hc_eq]
    have hstep2 : step (b, a) = (a, b) := by
      rwa [hstep1] at hfix'
    have he1 : stepExpOf true (a, b) = k₁ := by
      have := congrArg (fun l => l.getD 0 0) hpat
      simpa [halvingPatternOf] using this
    have he2 : stepExpOf true (b, a) = k₂ := by
      have := congrArg (fun l => l.getD 1 0) hpat
      simp only [halvingPatternOf, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.cons_append,
        Function.iterate_zero_apply, Function.iterate_one, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at this
      have hst_ab : stepOf true (a, b) = (b, a) := hstep1
      rw [hst_ab] at this
      exact this
    have hm1 := two_pow_stepExpOf_mul_next true (a, b)
    have hm2 := two_pow_stepExpOf_mul_next true (b, a)
    change 2 ^ stepExpOf true (a, b) * (step (a, b)).2 = 2 * b + a + 1 at hm1
    change 2 ^ stepExpOf true (b, a) * (step (b, a)).2 = 2 * a + b + 1 at hm2
    rw [he1, hstep1] at hm1
    rw [he2, hstep2] at hm2
    simp only at hm1 hm2
    interval_cases k₁ <;> interval_cases k₂ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hc : checkStepsMinAux true 1 3 1 [1, 3] = some (3, 1) := by decide
      obtain ⟨hiter, hpat, _⟩ := checkStepsMinAux_sound true 1 [1, 3] 3 1 3 1 hc
      exact ⟨(3, 1), ⟨by omega, ⟨by decide, by decide⟩, hiter⟩, hpat⟩
    · have hc : checkStepsMinAux true 1 1 1 [2, 2] = some (1, 1) := by decide
      obtain ⟨hiter, hpat, _⟩ := checkStepsMinAux_sound true 1 [2, 2] 1 1 1 1 hc
      exact ⟨(1, 1), ⟨by omega, ⟨by decide, by decide⟩, hiter⟩, hpat⟩
    · have hc : checkStepsMinAux true 1 1 3 [3, 1] = some (1, 3) := by decide
      obtain ⟨hiter, hpat, _⟩ := checkStepsMinAux_sound true 1 [3, 1] 1 3 1 3 hc
      exact ⟨(1, 3), ⟨by omega, ⟨by decide, by decide⟩, hiter⟩, hpat⟩

end C04EvenLoops
