/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Tactic

/-!
# Theorem 1: Ring Independent-Set Trace Formula & Unimodular Cycle Criterion

Proves Theorem 1 of *Even-Length Cycles Through Length 36 and Per-Length Finiteness for a
Second-Order Collatz Map* (`c04-loops-of-every-even-length`):

1. **Part (1) — Independent-set expansion & invariants:**
   - `trace_matQ_eq_indepSetSum`: for `L ≥ 2` and `k : Fin L → ℕ`,
     `(matQ (List.ofFn k)).trace = indepSetSum L k`.
   - `two_pow_div_indepSetSum` and `denomD_mod_two_pow`:
     `2 ^ ⌈L / 2⌉ ∣ tr(Q)` and `D(k) ≡ (-1)^L (mod 2 ^ ⌈L / 2⌉)`.
   - `trace_matQ_rotate`, `denomD_rotate`, `isUnimodular_rotate`,
     `indepSetSum_reverse`, `trace_matQ_reverse`, `denomD_reverse`, `isUnimodular_reverse`.
   - `card_indepSetsCycle_eq_lucas`: for `L ≥ 2`, `|ℐ(C_L)| = lucas L`.
   - `matN_four_swap`: `N_k N_3 N_1 N_j = N_{k-1} N_1 N_3 N_{j+1}` for `j ≥ 1, k ≥ 2`.
2. **Part (2) — Forward/backward affine equations and unimodular cycle criterion:**
   - Exact forward affine operator `forwardWalkQ` over `ℚ` and integral backward inverse
     `backwardWalkZ` over `ℤ`.
   - `det_one_sub_matP`: `det (1 - P) = D(k) / 2^S`.
   - `unimodular_criterion`: every primitive valid unimodular pattern `ks` of length `L ≥ 2`
     is the exact halving pattern of a unique primitive cycle of `T_{+1}` (if `Even L`) or
     `T_{-1}` (if `Odd L`).
   - `unimodular_odd_no_pos_cycle`: when `Odd L` and `IsUnimodular ks`, no cycle of `T_{+1}`
     has halving pattern `ks`.
3. **Conjecture implications:**
   - `combinatorial_implies_even_loops`: `C04CombinatorialConjecture → C04EvenLoopsConjecture`.
   - `even_loops_implies_infinite_cycles`: `C04EvenLoopsConjecture →` infinitely many
     primitive cycles of `T_{+1}`.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### Part 1: Closed-Walk Expansion & Independent-Set Trace Formula -/

/-- Reverse-order product of a list of `2 × 2` integer matrices:
`matListProd [A_1, ..., A_L] = A_L * ... * A_1`. -/
def matListProd : List (Matrix (Fin 2) (Fin 2) ℤ) → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | M :: Ms => matListProd Ms * M

theorem matQ_eq_matListProd (ks : List ℕ) :
    matQ ks = matListProd (ks.map matN) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [matQ_cons, List.map_cons, matListProd, ih]

theorem matListProd_ofFn_apply {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℤ) (r c : Fin 2) :
    (matListProd (List.ofFn A)) r c =
      ∑ s ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
        (fun s => s 0 = c ∧ s (Fin.last n) = r),
        ∏ j : Fin n, A j (s j.succ) (s j.castSucc) := by
  induction n generalizing c with
  | zero =>
    simp only [List.ofFn_zero, matListProd, Fin.prod_univ_zero]
    fin_cases r <;> fin_cases c <;> decide
  | succ n ih =>
    rw [List.ofFn_succ, matListProd, Matrix.mul_apply]
    simp_rw [ih (fun i => A i.succ), Finset.sum_mul]
    have hsig :
        (∑ x : Fin 2,
          ∑ i ∈ (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
            (fun s => s 0 = x ∧ s (Fin.last n) = r),
            (∏ j : Fin n, A j.succ (i j.succ) (i j.castSucc)) * A 0 x c) =
        ∑ p ∈ (Finset.univ : Finset (Fin 2)).sigma
            (fun x => (Finset.univ : Finset (Fin (n + 1) → Fin 2)).filter
              (fun s => s 0 = x ∧ s (Fin.last n) = r)),
          (∏ j : Fin n, A j.succ (p.2 j.succ) (p.2 j.castSucc)) * A 0 p.1 c := by
      rw [Finset.sum_sigma]
    rw [hsig]
    symm
    refine Finset.sum_nbij'
      (fun s => ⟨s 1, fun i => s i.succ⟩)
      (fun p => Fin.cons c p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      exact ⟨rfl, by rw [hlast]; exact hs.2⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : Fin.last (n + 1) = (Fin.last n).succ := by ext; simp
      exact ⟨rfl, by rw [hlast, Fin.cons_succ]; exact hp.2⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      funext i
      cases i using Fin.cases with
      | zero => simp [Fin.cons_zero, hs.1]
      | succ j => rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      refine Sigma.ext ?_ (heq_of_eq (by funext i; simp [Fin.cons_succ]))
      dsimp only
      rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
      exact hp.1
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [Fin.prod_univ_succ, mul_comm]
      congr 1
      simp [Fin.succ_zero_eq_one, Fin.castSucc_zero, hs.1]

/-- Cyclic successor on `Fin L` (`L ≥ 2`): `i ↦ (i + 1) % L`. -/
def succFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on `Fin L` (`L ≥ 2`): `i ↦ (i + L - 1) % L`. -/
def prevFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩

theorem succFin_prevFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    succFin hL (prevFin hL i) = i := by
  ext
  simp only [succFin, prevFin]
  by_cases hi : i.val = 0
  · have h1 : (0 + L - 1) % L = L - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hi, h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.val + L - 1) % L = i.val - 1 := by
      have : i.val + L - 1 = (i.val - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < L by omega)]
    rw [h1]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

theorem prevFin_succFin {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    prevFin hL (succFin hL i) = i := by
  ext
  simp only [succFin, prevFin]
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi]
    have h1 : i.val + 1 + L - 1 = i.val + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have h1 : i.val + 1 = L := by omega
    rw [h1, Nat.mod_self]
    have h2 : 0 + L - 1 = L - 1 := by omega
    have hlt : L - 1 < L := by omega
    rw [h2, Nat.mod_eq_of_lt hlt]
    omega

theorem succFin_injective {L : ℕ} (hL : 2 ≤ L) : Function.Injective (succFin hL) :=
  Function.LeftInverse.injective (prevFin_succFin hL)

theorem matListProd_ofFn_trace {L : ℕ} (hL : 2 ≤ L) (A : Fin L → Matrix (Fin 2) (Fin 2) ℤ) :
    (matListProd (List.ofFn A)).trace =
      ∑ t : Fin L → Fin 2, ∏ j : Fin L, A j (t j) (t (prevFin hL j)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [matListProd_ofFn_apply]
  have hsig :
      (∑ x : Fin 2,
        ∑ s ∈ (Finset.univ : Finset (Fin (L + 1) → Fin 2)).filter
          (fun s => s 0 = x ∧ s (Fin.last L) = x),
          ∏ j : Fin L, A j (s j.succ) (s j.castSucc)) =
      ∑ p ∈ (Finset.univ : Finset (Fin 2)).sigma
          (fun x => (Finset.univ : Finset (Fin (L + 1) → Fin 2)).filter
            (fun s => s 0 = x ∧ s (Fin.last L) = x)),
        ∏ j : Fin L, A j (p.2 j.succ) (p.2 j.castSucc) := by
    rw [Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_nbij'
    (fun p => fun j => p.2 j.succ)
    (fun t => ⟨t ⟨L - 1, by omega⟩, Fin.cons (t ⟨L - 1, by omega⟩) t⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t _
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨rfl, ?_⟩
    have hlast : Fin.last L = Fin.succ ⟨L - 1, by omega⟩ := by
      ext; simp; omega
    rw [hlast, Fin.cons_succ]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    have hlast : Fin.last L = Fin.succ ⟨L - 1, by omega⟩ := by
      ext; simp; omega
    have hr : p.2 (⟨L - 1, by omega⟩ : Fin L).succ = p.1 := by
      rw [← hlast]; exact hp.2
    refine Sigma.ext hr (heq_of_eq ?_)
    funext i
    cases i using Fin.cases with
    | zero => dsimp only; rw [Fin.cons_zero, hr, hp.1]
    | succ j => rfl
  · intro t _
    funext j
    rfl
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    by_cases hj : j.val = 0
    · let z : Fin L := ⟨0, by omega⟩
      have hj0 : j = z := Fin.ext hj
      have hp0 : prevFin hL z = ⟨L - 1, by omega⟩ := by
        ext; simp [prevFin, z, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      have hlast : Fin.last L = Fin.succ ⟨L - 1, by omega⟩ := by
        ext; simp; omega
      have hcz : z.castSucc = 0 := by ext; rfl
      dsimp only
      rw [hj0, hp0, ← hlast, hcz, hp.1, hp.2]
    · have hprev : (prevFin hL j).succ = j.castSucc := by
        ext
        simp only [prevFin, Fin.val_succ, Fin.val_castSucc]
        have hmod : (j.val + L - 1) % L = j.val - 1 := by
          have : j.val + L - 1 = (j.val - 1) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        omega
      dsimp only
      rw [hprev]

/-- **Theorem 1(1), Equation (2):** For every `L ≥ 2` and `k : Fin L → ℕ`, the trace of
`Q(k) = N_{k_L} ⋯ N_{k_1}` equals the ring independent-set sum
`I_L(k) = ∑_{I ∈ ℐ(C_L)} 2^{L - 2|I| + ∑_{j ∈ I} k_j}`. -/
theorem trace_matQ_eq_indepSetSum {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    (matQ (List.ofFn k)).trace = (indepSetSum L k : ℤ) := by
  rw [matQ_eq_matListProd, List.map_ofFn]
  change (matListProd (List.ofFn (fun j => matN (k j)))).trace = (indepSetSum L k : ℤ)
  rw [matListProd_ofFn_trace hL]
  have hbij :
      (∑ t : Fin L → Fin 2, ∏ j : Fin L, matN (k j) (t j) (t (prevFin hL j))) =
        ∑ I : Finset (Fin L),
          ∏ j : Fin L, matN (k j) (if j ∈ I then 0 else 1)
            (if prevFin hL j ∈ I then 0 else 1) := by
    refine Finset.sum_nbij'
      (fun t => Finset.univ.filter (fun j => t j = 0))
      (fun I => fun j => if j ∈ I then 0 else 1)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      ?_ ?_ ?_
    · intro t _
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize t j = x
      fin_cases x <;> rfl
    · intro I _
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j ∈ I <;> simp [hj]
    · intro t _
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (if t j = 0 then (0 : Fin 2) else 1) = t j := by
        generalize t j = x; fin_cases x <;> rfl
      have h2 : (if t (prevFin hL j) = 0 then (0 : Fin 2) else 1) = t (prevFin hL j) := by
        generalize t (prevFin hL j) = x; fin_cases x <;> rfl
      rw [h1, h2]
  rw [hbij]
  unfold indepSetSum indepSetsCycle
  rw [Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : IsIndepSetCycle L I
  · simp only [hI, ↓reduceIte]
    let S1 : Finset (Fin L) := I.image (succFin hL)
    let S2 : Finset (Fin L) := (I ∪ S1)ᶜ
    have hdisj_I_S1 : Disjoint I S1 := by
      rw [Finset.disjoint_left]
      intro x hxI hxS1
      simp only [S1, Finset.mem_image] at hxS1
      rcases hxS1 with ⟨i, hiI, rfl⟩
      exact hI i hiI hxI
    have hcard_S1 : S1.card = I.card := Finset.card_image_of_injective I (succFin_injective hL)
    have hcard_union : (I ∪ S1).card = 2 * I.card := by
      rw [Finset.card_union_of_disjoint hdisj_I_S1, hcard_S1]; omega
    have hcard_S2 : S2.card = L - 2 * I.card := by
      have hcompl : (I ∪ S1).card + S2.card = L := by
        simpa [S2, Fintype.card_fin] using Finset.card_add_card_compl (I ∪ S1)
      omega
    have huniv : (Finset.univ : Finset (Fin L)) = (I ∪ S1) ∪ S2 := by
      exact (Finset.union_compl (I ∪ S1)).symm
    rw [huniv, Finset.prod_union disjoint_compl_right, Finset.prod_union hdisj_I_S1]
    have hprod_I :
        (∏ j ∈ I, matN (k j) (if j ∈ I then 0 else 1) (if prevFin hL j ∈ I then 0 else 1)) =
          (2 : ℤ) ^ (∑ j ∈ I, k j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hprev : prevFin hL j ∉ I := by
        intro hp
        have hbad := hI (prevFin hL j) hp
        have heq : (⟨((prevFin hL j).val + 1) % L,
            Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (prevFin hL j).isLt)⟩ : Fin L) = j :=
          succFin_prevFin hL j
        rw [heq] at hbad
        exact hbad hj
      simp [hj, hprev, matN]
    have hprod_S1 :
        (∏ j ∈ S1, matN (k j) (if j ∈ I then 0 else 1) (if prevFin hL j ∈ I then 0 else 1)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjI : j ∉ I := Finset.disjoint_right.mp hdisj_I_S1 hj
      simp only [S1, Finset.mem_image] at hj
      rcases hj with ⟨i, hiI, rfl⟩
      have hprev : prevFin hL (succFin hL i) ∈ I := by
        rw [prevFin_succFin hL i]; exact hiI
      simp [hjI, hprev, matN]
    have hprod_S2 :
        (∏ j ∈ S2, matN (k j) (if j ∈ I then 0 else 1) (if prevFin hL j ∈ I then 0 else 1)) =
          (2 : ℤ) ^ (L - 2 * I.card) := by
      have hconst : ∀ j ∈ S2,
          matN (k j) (if j ∈ I then 0 else 1) (if prevFin hL j ∈ I then 0 else 1) = 2 := by
        intro j hj
        simp only [S2, Finset.mem_compl, Finset.mem_union, not_or] at hj
        have hprev : prevFin hL j ∉ I := by
          intro hp
          apply hj.2
          simp only [S1, Finset.mem_image]
          exact ⟨prevFin hL j, hp, succFin_prevFin hL j⟩
        simp [hj.1, hprev, matN]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_S2]
    rw [hprod_I, hprod_S1, hprod_S2, mul_one, ← pow_add, add_comm]
    push_cast
    rfl
  · simp only [hI, ↓reduceIte]
    unfold IsIndepSetCycle at hI
    push Not at hI
    rcases hI with ⟨i, hiI, hsuccI⟩
    let j : Fin L := succFin hL i
    have hjI : j ∈ I := hsuccI
    have hpI : prevFin hL j ∈ I := by
      change prevFin hL (succFin hL i) ∈ I
      rw [prevFin_succFin hL i]
      exact hiI
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hjI, hpI, matN]

/-- Every term in `I_L(k)` is divisible by `2 ^ ⌈L / 2⌉` when `k_j ≥ 1`. -/
theorem two_pow_div_indepSetSum {L : ℕ} (hL : 2 ≤ L) {k : Fin L → ℕ} (hk : ∀ j, 1 ≤ k j) :
    2 ^ ((L + 1) / 2) ∣ indepSetSum L k := by
  unfold indepSetSum
  refine Finset.dvd_sum fun I hI => ?_
  simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hI
  have h2card : 2 * I.card ≤ L := two_mul_card_le_of_isIndepSetCycle hL hI
  have hsum : I.card ≤ ∑ j ∈ I, k j := by
    calc
      I.card = ∑ _j ∈ I, 1 := by simp
      _ ≤ ∑ j ∈ I, k j := Finset.sum_le_sum fun j _ => hk j
  exact pow_dvd_pow 2 (by omega)

/-- Divisibility of `tr(Q)` by `2 ^ ⌈L / 2⌉`. -/
theorem two_pow_div_trace_matQ {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace := by
  let k : Fin ks.length → ℕ := fun j => ks[j.val]
  have hof : List.ofFn k = ks := List.ofFn_getElem
  have hk' : ∀ j, 1 ≤ k j := fun j => hk (ks[j.val]) (List.getElem_mem _)
  have htr : (matQ ks).trace = (indepSetSum ks.length k : ℤ) := by
    conv_lhs => rw [← hof]
    exact trace_matQ_eq_indepSetSum hL k
  rw [htr]
  exact_mod_cast two_pow_div_indepSetSum hL hk'

theorem length_le_sum_of_valid : ∀ {ks : List ℕ}, IsValidPattern ks → ks.length ≤ ks.sum
  | [], _ => by simp
  | a :: t, hk => by
    have ha : 1 ≤ a := hk a List.mem_cons_self
    have ht : t.length ≤ t.sum :=
      length_le_sum_of_valid (fun x hx => hk x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Congruence `D(k) ≡ (-1)^L (mod 2 ^ ⌈L / 2⌉)`. -/
theorem denomD_mod_two_pow {ks : List ℕ} (hL : 2 ≤ ks.length) (hk : IsValidPattern ks) :
    (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ denomD ks - (-1 : ℤ) ^ ks.length := by
  have hsub : denomD ks - (-1 : ℤ) ^ ks.length = (2 : ℤ) ^ ks.sum - (matQ ks).trace := by
    unfold denomD; ring
  rw [hsub]
  have hS : ks.length ≤ ks.sum := length_le_sum_of_valid hk
  have hd1 : (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (2 : ℤ) ^ ks.sum :=
    pow_dvd_pow 2 (by omega)
  have hd2 : (2 : ℤ) ^ ((ks.length + 1) / 2) ∣ (matQ ks).trace :=
    two_pow_div_trace_matQ hL hk
  exact dvd_sub hd1 hd2

/-- `tr(Q(k))` is invariant under arbitrary cyclic shifts. -/
theorem trace_matQ_rotate (ks : List ℕ) (r : ℕ) :
    (matQ (ks.rotate r)).trace = (matQ ks).trace := by
  have hstep : ∀ l : List ℕ, (matQ (l.rotate 1)).trace = (matQ l).trace := fun l => by
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.rotate_cons_succ, List.rotate_zero, matQ_concat, matQ_cons]
      exact Matrix.trace_mul_comm (matN a) (matQ t)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← List.rotate_rotate, hstep, ih]

theorem denomD_rotate (ks : List ℕ) (r : ℕ) :
    denomD (ks.rotate r) = denomD ks := by
  unfold denomD
  rw [trace_matQ_rotate, List.length_rotate, (List.rotate_perm ks r).sum_eq]

theorem isUnimodular_rotate (ks : List ℕ) (r : ℕ) :
    IsUnimodular (ks.rotate r) ↔ IsUnimodular ks := by
  rw [isUnimodular_iff_denomD, isUnimodular_iff_denomD, denomD_rotate, List.length_rotate]

private theorem isIndepSetCycle_image_rev {L : ℕ} (hL : 2 ≤ L) {I : Finset (Fin L)}
    (hI : IsIndepSetCycle L I) : IsIndepSetCycle L (I.image Fin.rev) := by
  intro i hi hsucc
  simp only [Finset.mem_image] at hi hsucc
  rcases hi with ⟨a, haI, rfl⟩
  rcases hsucc with ⟨b, hbI, hb⟩
  have hval : (L - (b.val + 1)) = ((L - (a.val + 1)) + 1) % L := by
    have := congrArg Fin.val hb
    simpa [Fin.rev] using this
  have hba : (⟨(b.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)⟩ : Fin L) = a := by
    ext
    simp only
    by_cases ha0 : a.val = 0
    · have h1 : L - (0 + 1) + 1 = L := by omega
      rw [ha0, h1, Nat.mod_self] at hval
      have hbL : b.val = L - 1 := by omega
      rw [hbL]
      have h2 : L - 1 + 1 = L := by omega
      rw [h2, Nat.mod_self, ha0]
    · have hlt : L - (a.val + 1) + 1 < L := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval
      have hba' : b.val + 1 = a.val := by omega
      rw [hba', Nat.mod_eq_of_lt a.isLt]
  exact hI b hbI (hba.symm ▸ haI)

/-- `I_L(k)` is invariant under reversing `k`. -/
theorem indepSetSum_reverse {L : ℕ} (hL : 2 ≤ L) (k : Fin L → ℕ) :
    indepSetSum L (fun j => k (Fin.rev j)) = indepSetSum L k := by
  unfold indepSetSum
  refine Finset.sum_nbij'
    (fun I => I.image Fin.rev)
    (fun I => I.image Fin.rev)
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    exact isIndepSetCycle_image_rev hL hI
  · intro I hI
    simp only [indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    exact isIndepSetCycle_image_rev hL hI
  · intro I _
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩
  · intro I _
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨Fin.rev x, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩
  · intro I _
    have hcard : (I.image Fin.rev).card = I.card :=
      Finset.card_image_of_injective I Fin.rev_injective
    have hsum : ∑ j ∈ I.image Fin.rev, k j = ∑ j ∈ I, k (Fin.rev j) :=
      Finset.sum_image (fun a _ b _ h => Fin.rev_injective h)
    rw [hcard, hsum]

/-- `tr(Q(k))` is invariant under reversing `k`. -/
theorem trace_matQ_reverse (ks : List ℕ) :
    (matQ ks.reverse).trace = (matQ ks).trace := by
  by_cases hL : 2 ≤ ks.length
  · let k : Fin ks.length → ℕ := fun j => ks[j.val]
    have hof : List.ofFn k = ks := List.ofFn_getElem
    have hrev : List.ofFn (fun j => k (Fin.rev j)) = ks.reverse := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simp only [List.getElem_ofFn, List.getElem_reverse, k, Fin.rev]
      congr 1
      omega
    rw [← hrev, trace_matQ_eq_indepSetSum hL, indepSetSum_reverse hL,
      ← trace_matQ_eq_indepSetSum hL, hof]
  · cases ks with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b u => simp at hL

theorem denomD_reverse (ks : List ℕ) :
    denomD ks.reverse = denomD ks := by
  unfold denomD
  rw [trace_matQ_reverse, List.length_reverse, List.sum_reverse]

theorem isUnimodular_reverse (ks : List ℕ) :
    IsUnimodular ks.reverse ↔ IsUnimodular ks := by
  rw [isUnimodular_iff_denomD, isUnimodular_iff_denomD, denomD_reverse, List.length_reverse]

/-- Exact 4-matrix swap identity from Section 4.2:
`N_k N_3 N_1 N_j = N_{k-1} N_1 N_3 N_{j+1}` for all `j ≥ 1, k ≥ 2`. -/
theorem matN_four_swap {j k : ℕ} (hk : 2 ≤ k) :
    matN k * matN 3 * matN 1 * matN j =
      matN (k - 1) * matN 1 * matN 3 * matN (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [matN, Matrix.mul_apply, Fin.sum_univ_two, pow_succ] <;> ring

/-! ### Cardinality of `ℐ(C_L)` Equals the `L`-th Lucas Number -/

/-- `I ⊆ Fin m` is an independent set of the path graph `P_m` iff no `i` and `i + 1` both
lie in `I`. -/
def IsIndepSetPath (m : ℕ) (I : Finset (Fin m)) : Prop :=
  ∀ i : Fin m, (h : i.val + 1 < m) → i ∈ I → ⟨i.val + 1, h⟩ ∉ I

instance (m : ℕ) (I : Finset (Fin m)) : Decidable (IsIndepSetPath m I) := by
  unfold IsIndepSetPath
  infer_instance

/-- The finset `ℐ(P_m)` of all independent sets of the path graph `P_m`. -/
def indepSetsPath (m : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (IsIndepSetPath m)

theorem card_indepSetsPath (m : ℕ) : (indepSetsPath m).card = Nat.fib (m + 2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      let last : Fin (n + 2) := Fin.last (n + 1)
      let S_out := (indepSetsPath (n + 2)).filter (fun I => last ∉ I)
      let S_in := (indepSetsPath (n + 2)).filter (fun I => last ∈ I)
      have hpart : (indepSetsPath (n + 2)).card = S_in.card + S_out.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext I; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro I h1 h2
          simp only [S_in, S_out, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hcard_out : S_out.card = (indepSetsPath (n + 1)).card := by
        refine Finset.card_bij
          (fun I _ => I.preimage Fin.castSucc (Fin.castSucc_injective (n + 1)).injOn)
          ?_ ?_ ?_
        · intro I hI
          simp only [S_out, indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
          intro i hi h1 h2
          simp only [Finset.mem_preimage] at h1 h2
          exact hI.1 i.castSucc (by simp; omega) h1 h2
        · intro I₁ hI₁ I₂ hI₂ heq
          simp only [S_out, Finset.mem_filter] at hI₁ hI₂
          ext x
          cases x using Fin.lastCases with
          | last => exact iff_of_false hI₁.2 hI₂.2
          | cast j =>
            have := Finset.ext_iff.mp heq j
            simpa only [Finset.mem_preimage] using this
        · intro J hJ
          simp only [indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          refine ⟨J.image Fin.castSucc, ?_, ?_⟩
          · simp only [S_out, indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro i hi h1 h2
              simp only [Finset.mem_image] at h1 h2
              rcases h1 with ⟨a, haJ, ha⟩
              rcases h2 with ⟨b, hbJ, hb⟩
              have ha' : a.val = i.val := congrArg Fin.val ha
              have hb' : b.val = i.val + 1 := congrArg Fin.val hb
              have hab : b = ⟨a.val + 1, by omega⟩ := by ext; simp only; omega
              exact hJ a (by omega) haJ (hab ▸ hbJ)
            · simp only [Finset.mem_image, not_exists, not_and]
              intro a _ h; exact Fin.castSucc_ne_last a h
          · ext j
            simp [Fin.castSucc_inj]
      let emb2 : Fin n ↪ Fin (n + 2) :=
        ⟨fun j => ⟨j.val, by omega⟩, fun a b h => by ext; simpa using congrArg Fin.val h⟩
      have hemb2 : ∀ j : Fin n, (emb2 j).val = j.val := fun _ => rfl
      have hcard_in : S_in.card = (indepSetsPath n).card := by
        refine Finset.card_bij
          (fun I _ => I.preimage emb2 emb2.injective.injOn)
          ?_ ?_ ?_
        · intro I hI
          simp only [S_in, indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
          intro i hi h1 h2
          simp only [Finset.mem_preimage] at h1 h2
          have hlt : (emb2 i).val + 1 < n + 2 := by rw [hemb2]; omega
          have heq : (⟨(emb2 i).val + 1, hlt⟩ : Fin (n + 2)) = emb2 ⟨i.val + 1, hi⟩ := by
            ext; simp [hemb2]
          exact hI.1 (emb2 i) hlt h1 (heq ▸ h2)
        · intro I₁ hI₁ I₂ hI₂ heq
          simp only [S_in, indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hI₁ hI₂
          ext x
          by_cases hx1 : x = last
          · subst hx1; exact iff_of_true hI₁.2 hI₂.2
          · by_cases hx2 : x.val = n
            · have hno : ∀ {I : Finset (Fin (n + 2))}, IsIndepSetPath (n + 2) I → last ∈ I → x ∉ I := by
                intro I hI hLmem hx
                have hlt : x.val + 1 < n + 2 := by omega
                have hlast : (⟨x.val + 1, hlt⟩ : Fin (n + 2)) = last := by ext; simp [last, hx2]
                exact hI x hlt hx (hlast ▸ hLmem)
              exact iff_of_false (hno hI₁.1 hI₁.2) (hno hI₂.1 hI₂.2)
            · have hxlt : x.val < n := by
                have : x.val ≠ n + 1 := fun h => hx1 (by ext; simpa [last] using h)
                omega
              let j : Fin n := ⟨x.val, hxlt⟩
              have hj : emb2 j = x := by ext; exact hemb2 j
              have := Finset.ext_iff.mp heq j
              simpa only [Finset.mem_preimage, hj] using this
        · intro J hJ
          simp only [indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
          refine ⟨insert last (J.map emb2), ?_, ?_⟩
          · simp only [S_in, indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, Finset.mem_insert_self _ _⟩
            intro i hi h1 h2
            simp only [Finset.mem_insert, Finset.mem_map] at h1 h2
            rcases h1 with rfl | ⟨a, haJ, rfl⟩
            · simp [last] at hi
            · rcases h2 with hlast | ⟨b, hbJ, hb⟩
              · have hval := congrArg Fin.val hlast
                simp only [hemb2, last, Fin.val_last] at hval
                omega
              · have hval := congrArg Fin.val hb
                simp only [hemb2] at hval
                have hab : b = ⟨a.val + 1, by omega⟩ := by ext; omega
                exact hJ a (by omega) haJ (hab ▸ hbJ)
          · ext j
            simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map]
            constructor
            · rintro (hlast | ⟨a, haJ, ha⟩)
              · exfalso
                have hval := congrArg Fin.val hlast
                simp only [hemb2, last, Fin.val_last] at hval
                omega
              · exact emb2.injective ha ▸ haJ
            · intro hj; right; exact ⟨j, hj, rfl⟩
      rw [hpart, hcard_in, hcard_out, ih n (by omega), ih (n + 1) (by omega)]
      have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      exact hfib.symm

/-- For every `L ≥ 2`, the number of independent sets of the cycle graph `C_L` is `lucas L`. -/
theorem card_indepSetsCycle_eq_lucas {L : ℕ} (hL : 2 ≤ L) :
    (indepSetsCycle L).card = lucas L := by
  match L with
  | 0 => omega
  | 1 => omega
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    let last : Fin (n + 4) := Fin.last (n + 3)
    let S_out := (indepSetsCycle (n + 4)).filter (fun I => last ∉ I)
    let S_in := (indepSetsCycle (n + 4)).filter (fun I => last ∈ I)
    have hpart : (indepSetsCycle (n + 4)).card = S_out.card + S_in.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext I; simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro I h1 h2
        simp only [S_in, S_out, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    have hcard_out : S_out.card = (indepSetsPath (n + 3)).card := by
      refine Finset.card_bij
        (fun I _ => I.preimage Fin.castSucc (Fin.castSucc_injective (n + 3)).injOn)
        ?_ ?_ ?_
      · intro I hI
        simp only [S_out, indepSetsCycle, indepSetsPath, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI ⊢
        intro i hi h1 h2
        simp only [Finset.mem_preimage] at h1 h2
        have hbad := hI.1 i.castSucc h1
        have heq : (⟨(i.castSucc.val + 1) % (n + 4), Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) =
            (⟨i.val + 1, hi⟩ : Fin (n + 3)).castSucc := by
          ext; simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 4)]
        rw [heq] at hbad
        exact hbad h2
      · intro I₁ hI₁ I₂ hI₂ heq
        simp only [S_out, Finset.mem_filter] at hI₁ hI₂
        ext x
        cases x using Fin.lastCases with
        | last => exact iff_of_false hI₁.2 hI₂.2
        | cast j =>
          have := Finset.ext_iff.mp heq j
          simpa only [Finset.mem_preimage] using this
      · intro J hJ
        simp only [indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        refine ⟨J.image Fin.castSucc, ?_, ?_⟩
        · simp only [S_out, indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i h1 h2
            simp only [Finset.mem_image] at h1 h2
            rcases h1 with ⟨a, haJ, rfl⟩
            rcases h2 with ⟨b, hbJ, hb⟩
            have ha_lt : a.val + 1 < n + 4 := by omega
            have hval : b.val = a.val + 1 := by
              have := congrArg Fin.val hb
              simp [Nat.mod_eq_of_lt ha_lt] at this
              exact this
            have hb_eq : b = ⟨a.val + 1, by omega⟩ := by ext; exact hval
            exact hJ a (by omega) haJ (hb_eq ▸ hbJ)
          · simp only [Finset.mem_image, not_exists, not_and]
            intro a _ h; exact Fin.castSucc_ne_last a h
        · ext j; simp [Fin.castSucc_inj]
    let emb : Fin (n + 1) ↪ Fin (n + 4) :=
      ⟨fun j => ⟨j.val + 1, by omega⟩, fun a b h => by
        ext; have := congrArg Fin.val h; simp at this; omega⟩
    have hemb : ∀ j : Fin (n + 1), (emb j).val = j.val + 1 := fun _ => rfl
    have hcard_in : S_in.card = (indepSetsPath (n + 1)).card := by
      refine Finset.card_bij
        (fun I _ => I.preimage emb emb.injective.injOn)
        ?_ ?_ ?_
      · intro I hI
        simp only [S_in, indepSetsCycle, indepSetsPath, Finset.mem_filter, Finset.mem_univ,
          true_and] at hI ⊢
        intro i hi h1 h2
        simp only [Finset.mem_preimage] at h1 h2
        have hbad := hI.1 (emb i) h1
        have heq : (⟨((emb i).val + 1) % (n + 4), Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) =
            emb ⟨i.val + 1, hi⟩ := by
          ext
          simp only [hemb]
          exact Nat.mod_eq_of_lt (by omega)
        rw [heq] at hbad
        exact hbad h2
      · intro I₁ hI₁ I₂ hI₂ heq
        simp only [S_in, indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and] at hI₁ hI₂
        ext x
        by_cases hxlast : x = last
        · subst hxlast; exact iff_of_true hI₁.2 hI₂.2
        · by_cases hx0 : x.val = 0
          · have hno : ∀ {I : Finset (Fin (n + 4))}, IsIndepSetCycle (n + 4) I → last ∈ I → x ∉ I := by
              intro I hI hLmem hx
              have hbad := hI last hLmem
              have heq0 : (⟨(last.val + 1) % (n + 4), Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) = x := by
                ext; simp [last, hx0]
              exact hbad (heq0.symm ▸ hx)
            exact iff_of_false (hno hI₁.1 hI₁.2) (hno hI₂.1 hI₂.2)
          · by_cases hxp : x.val = n + 2
            · have hno : ∀ {I : Finset (Fin (n + 4))}, IsIndepSetCycle (n + 4) I → last ∈ I → x ∉ I := by
                intro I hI hLmem hx
                have hbad := hI x hx
                have heqL : (⟨(x.val + 1) % (n + 4), Nat.mod_lt _ (by omega)⟩ : Fin (n + 4)) = last := by
                  ext; simp [last, hxp, Nat.mod_eq_of_lt (by omega : n + 2 + 1 < n + 4)]
                exact hbad (heqL.symm ▸ hLmem)
              exact iff_of_false (hno hI₁.1 hI₁.2) (hno hI₂.1 hI₂.2)
            · have hx_ne : x.val ≠ n + 3 := fun h => hxlast (by ext; simpa [last] using h)
              let j : Fin (n + 1) := ⟨x.val - 1, by omega⟩
              have hj : emb j = x := by
                ext; rw [hemb]; simp only [j]; omega
              have := Finset.ext_iff.mp heq j
              simpa only [Finset.mem_preimage, hj] using this
      · intro J hJ
        simp only [indepSetsPath, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        refine ⟨insert last (J.map emb), ?_, ?_⟩
        · simp only [S_in, indepSetsCycle, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Finset.mem_insert_self _ _⟩
          intro i h1 h2
          simp only [Finset.mem_insert, Finset.mem_map] at h1 h2
          rcases h1 with rfl | ⟨a, haJ, rfl⟩
          · rcases h2 with hL2 | ⟨b, _, hb⟩
            · have := congrArg Fin.val hL2; simp [last] at this
            · have hval := congrArg Fin.val hb
              simp only [hemb, last, Fin.val_last] at hval
              have hmod : (n + 3 + 1) % (n + 4) = 0 := by
                have : n + 3 + 1 = n + 4 := by omega
                rw [this, Nat.mod_self]
              rw [hmod] at hval
              omega
          · rcases h2 with hL2 | ⟨b, hbJ, hb⟩
            · have hval := congrArg Fin.val hL2
              simp only [hemb, last, Fin.val_last] at hval
              rw [Nat.mod_eq_of_lt (show a.val + 1 + 1 < n + 4 by omega)] at hval
              omega
            · have hval := congrArg Fin.val hb
              simp only [hemb] at hval
              rw [Nat.mod_eq_of_lt (show a.val + 1 + 1 < n + 4 by omega)] at hval
              have hb_eq : b = ⟨a.val + 1, by omega⟩ := by ext; simp only; omega
              exact hJ a (by omega) haJ (hb_eq ▸ hbJ)
        · ext j
          simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map]
          constructor
          · rintro (hlast | ⟨a, haJ, ha⟩)
            · exfalso
              have hval := congrArg Fin.val hlast
              simp only [hemb, last, Fin.val_last] at hval
              omega
            · exact emb.injective ha ▸ haJ
          · intro hj; right; exact ⟨j, hj, rfl⟩
    rw [hpart, hcard_out, hcard_in, card_indepSetsPath, card_indepSetsPath,
      lucas_eq_fib_add (n + 4) (by omega)]
    rfl

/-! ### Part 2: Forward & Backward Affine Equations and Unimodular Cycle Criterion -/

/-- Rational transfer matrix `N_k` over `ℚ`. -/
def matNQ (k : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, (2 : ℚ) ^ k; 1, 2]

/-- Rational product transfer matrix `Q(k)` over `ℚ`. -/
def matQQ : List ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | [] => 1
  | k :: ks => matQQ ks * matNQ k

theorem matQQ_eq_map_int (ks : List ℕ) :
    matQQ ks = (matQ ks).map (Int.cast : ℤ → ℚ) := by
  induction ks with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [matQQ, matQ]
  | cons k ks ih =>
    rw [matQQ, matQ_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matNQ, matN, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_matQQ (ks : List ℕ) :
    (matQQ ks).trace = ((matQ ks).trace : ℚ) := by
  rw [matQQ_eq_map_int]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem det_matQQ (ks : List ℕ) :
    (matQQ ks).det = (-1 : ℚ) ^ ks.length * (2 : ℚ) ^ ks.sum := by
  rw [matQQ_eq_map_int]
  have hdet : ((matQ ks).map (Int.cast : ℤ → ℚ)).det = ((matQ ks).det : ℚ) := by
    simp [Matrix.det_fin_two]
  rw [hdet, det_matQ]
  push_cast
  rfl

/-- Normalized transfer matrix `P(k) = 2^{-S} Q(k)` over `ℚ`. -/
def matP (ks : List ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  ((2 : ℚ) ^ ks.sum)⁻¹ • matQQ ks

theorem matP_nil : matP [] = 1 := by
  simp [matP, matQQ]

theorem matP_cons (k : ℕ) (ks : List ℕ) :
    matP (k :: ks) = matP ks * (((2 : ℚ) ^ k)⁻¹ • matNQ k) := by
  simp only [matP, matQQ, List.sum_cons, pow_add, mul_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]

theorem trace_matP (ks : List ℕ) :
    (matP ks).trace = ((matQ ks).trace : ℚ) / (2 : ℚ) ^ ks.sum := by
  rw [matP, Matrix.trace_smul, smul_eq_mul, trace_matQQ, div_eq_inv_mul]

theorem det_matP (ks : List ℕ) :
    (matP ks).det = (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum := by
  rw [matP, Matrix.det_smul, Fintype.card_fin, det_matQQ]
  have h2 : (2 : ℚ) ^ ks.sum ≠ 0 := by positivity
  field_simp [h2]

/-- Determinant of `I - P(k)` equals `D(k) / 2^S`. -/
theorem det_one_sub_matP (ks : List ℕ) :
    (1 - matP ks).det = (denomD ks : ℚ) / (2 : ℚ) ^ ks.sum := by
  have h22 : ∀ M : Matrix (Fin 2) (Fin 2) ℚ, (1 - M).det = 1 - M.trace + M.det := by
    intro M
    simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  rw [h22, trace_matP, det_matP]
  unfold denomD
  have h2 : (2 : ℚ) ^ ks.sum ≠ 0 := by positivity
  push_cast
  field_simp [h2]

/-- Forward affine step over `ℚ`: `(x, y) ↦ (y, (2y + x + c) / 2^k)`. -/
def forwardStepQ (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) : Fin 2 → ℚ :=
  ((2 : ℚ) ^ k)⁻¹ • (matNQ k).mulVec v + (c / (2 : ℚ) ^ k) • ![0, 1]

/-- Composed forward affine walk over `ℚ` along `ks`. -/
def forwardWalkQ : List ℕ → ℚ → (Fin 2 → ℚ) → (Fin 2 → ℚ)
  | [], _, v => v
  | k :: ks, c, v => forwardWalkQ ks c (forwardStepQ k c v)

/-- Translation vector `t(k) ∈ ℚ^2` for `c = 1`, so `forwardWalkQ ks c v = P v + c • t`. -/
def transVecQ : List ℕ → Fin 2 → ℚ
  | [] => 0
  | k :: ks => (matP ks).mulVec (((2 : ℚ) ^ k)⁻¹ • ![0, 1]) + transVecQ ks

theorem forwardStepQ_apply (k : ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardStepQ k c v = ![v 1, (2 * v 1 + v 0 + c) / (2 : ℚ) ^ k] := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [forwardStepQ, matNQ, dotProduct, Fin.sum_univ_two]
  · simp [forwardStepQ, matNQ, dotProduct, Fin.sum_univ_two]
    field_simp [h2]
    ring

theorem forwardWalkQ_eq_affine (ks : List ℕ) (c : ℚ) (v : Fin 2 → ℚ) :
    forwardWalkQ ks c v = (matP ks).mulVec v + c • transVecQ ks := by
  induction ks generalizing v with
  | nil =>
    simp [forwardWalkQ, matP_nil, transVecQ]
  | cons k ks ih =>
    rw [forwardWalkQ, ih (forwardStepQ k c v), forwardStepQ, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      matP_cons, transVecQ, smul_add, add_assoc]
    congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mulVec]
    · congr 1
      rw [Matrix.mulVec_smul, smul_smul, div_eq_mul_inv]

/-- Every entry of `matQQ ks` is nonnegative. -/
theorem matQQ_nonneg (ks : List ℕ) (i j : Fin 2) : 0 ≤ matQQ ks i j := by
  induction ks generalizing i j with
  | nil =>
    fin_cases i <;> fin_cases j <;> simp [matQQ]
  | cons k ks ih =>
    rw [matQQ, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := ih i 0
    have h1 := ih i 1
    have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
    fin_cases j <;> simp [matNQ] <;> nlinarith

/-- For `L ≥ 2`, every entry of `matQQ ks` is strictly positive. -/
theorem matQQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matQQ ks i j := by
  match ks with
  | [] => simp at hL
  | [_] => simp at hL
  | [k₁, k₂] =>
    fin_cases i <;> fin_cases j <;>
      simp [matQQ, matNQ, Matrix.mul_apply, Fin.sum_univ_two]
    positivity
  | k :: k₁ :: k₂ :: rest =>
    have ih : ∀ r c, 0 < matQQ (k₁ :: k₂ :: rest) r c :=
      fun r c => matQQ_pos (by simp) r c
    rw [matQQ, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := ih i 0
    have h1 := ih i 1
    have hp : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    fin_cases j <;> simp [matNQ] <;> nlinarith

/-- For `L ≥ 2`, every entry of `matP ks` is strictly positive. -/
theorem matP_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i j : Fin 2) :
    0 < matP ks i j := by
  rw [matP, Matrix.smul_apply, smul_eq_mul]
  have h1 : 0 < ((2 : ℚ) ^ ks.sum)⁻¹ := by positivity
  exact mul_pos h1 (matQQ_pos hL i j)

/-- Every entry of `transVecQ ks` is nonnegative. -/
theorem transVecQ_nonneg (ks : List ℕ) (i : Fin 2) : 0 ≤ transVecQ ks i := by
  induction ks generalizing i with
  | nil => simp [transVecQ]
  | cons k ks ih =>
    rw [transVecQ, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : 0 ≤ matP ks i 1 := by
      rw [matP, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (matQQ_nonneg ks i 1)
    have h2 := ih i
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, mul_one]
    positivity

/-- For `L ≥ 2`, every entry of `transVecQ ks` is strictly positive. -/
theorem transVecQ_pos {ks : List ℕ} (hL : 2 ≤ ks.length) (i : Fin 2) :
    0 < transVecQ ks i := by
  match ks with
  | [] => simp at hL
  | [_] => simp at hL
  | [k₁, k₂] =>
    fin_cases i
    · simp [transVecQ, matP, matQQ, matNQ]
    · simp [transVecQ, matP, matQQ, matNQ]
      positivity
  | k :: k₁ :: k₂ :: rest =>
    have hih : 0 < transVecQ (k₁ :: k₂ :: rest) i := transVecQ_pos (by simp) i
    rw [transVecQ, Pi.add_apply]
    have hnonneg : 0 ≤ (matP (k₁ :: k₂ :: rest)).mulVec (((2 : ℚ) ^ k)⁻¹ • ![0, 1]) i := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : 0 ≤ matP (k₁ :: k₂ :: rest) i 1 := by
        rw [matP, Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg (by positivity) (matQQ_nonneg _ i 1)
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, mul_one]
      positivity
    linarith

/-- Backward integral matrix `M_k = [[-2, 2^k], [1, 0]] = (2^{-k} N_k)^{-1} ∈ M_2(ℤ)`. -/
def matM (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-2, (2 : ℤ) ^ k; 1, 0]

/-- Product of backward integral matrices `M(k) = M_{k_1} ⋯ M_{k_L} ∈ M_2(ℤ)`. -/
def matMProd : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | k :: ks => matM k * matMProd ks

/-- Integral backward affine step `G_{k, c}(x, y) = (2^k y - 2 x - c, x)`. -/
def backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![(2 : ℤ) ^ k * v 1 - 2 * v 0 - c, v 0]

/-- Composed integral backward walk `G = G_{k_1, c} ∘ ⋯ ∘ G_{k_L, c}` over `ℤ`. -/
def backwardWalkZ : List ℕ → ℤ → (Fin 2 → ℤ) → (Fin 2 → ℤ)
  | [], _, v => v
  | k :: ks, c, v => backwardStepZ k c (backwardWalkZ ks c v)

/-- Integral backward translation vector `w ∈ ℤ^2`. -/
def backwardTransZ : List ℕ → ℤ → Fin 2 → ℤ
  | [], _ => 0
  | k :: ks, c => (matM k).mulVec (backwardTransZ ks c) - c • ![1, 0]

theorem backwardStepZ_eq_affine (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardStepZ k c v = (matM k).mulVec v - c • ![1, 0] := by
  ext i
  fin_cases i
  · simp [backwardStepZ, matM, dotProduct, Fin.sum_univ_two]; ring
  · simp [backwardStepZ, matM, dotProduct, Fin.sum_univ_two]

theorem backwardWalkZ_eq_affine (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    backwardWalkZ ks c v = (matMProd ks).mulVec v + backwardTransZ ks c := by
  induction ks with
  | nil => simp [backwardWalkZ, matMProd, backwardTransZ]
  | cons k ks ih =>
    rw [backwardWalkZ, ih, backwardStepZ_eq_affine, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, matMProd, backwardTransZ, add_sub_assoc]

theorem forwardStepQ_backwardStepZ (k : ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardStepQ k (c : ℚ) (fun i => (backwardStepZ k c v i : ℚ)) = fun i => (v i : ℚ) := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [forwardStepQ_apply]
  ext i
  fin_cases i <;> simp [backwardStepZ]
  field_simp [h2]
  ring

theorem forwardWalkQ_backwardWalkZ (ks : List ℕ) (c : ℤ) (v : Fin 2 → ℤ) :
    forwardWalkQ ks (c : ℚ) (fun i => (backwardWalkZ ks c v i : ℚ)) = fun i => (v i : ℚ) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih =>
    rw [forwardWalkQ, backwardWalkZ, forwardStepQ_backwardStepZ, ih]

theorem matM_mul_matP_single (k : ℕ) :
    (matM k).map (Int.cast : ℤ → ℚ) * (((2 : ℚ) ^ k)⁻¹ • matNQ k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matM, matNQ, Matrix.mul_apply, Fin.sum_univ_two]

theorem matMProd_mul_matP (ks : List ℕ) :
    (matMProd ks).map (Int.cast : ℤ → ℚ) * matP ks = 1 := by
  induction ks with
  | nil =>
    rw [matMProd, matP_nil, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons k ks ih =>
    rw [matMProd, matP_cons]
    have hmap : (matM k * matMProd ks).map (Int.cast : ℤ → ℚ) =
        (matM k).map (Int.cast : ℤ → ℚ) * (matMProd ks).map (Int.cast : ℤ → ℚ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmap, Matrix.mul_assoc, ← Matrix.mul_assoc ((matMProd ks).map _), ih, Matrix.one_mul,
      matM_mul_matP_single]

/-- Under `IsUnimodular ks`, `det (1 - M) = 1` in `ℤ`, so `1 - M ∈ SL_2(ℤ)`. -/
theorem det_one_sub_matMProd_of_unimodular {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matMProd ks).det = 1 := by
  have hq : (((1 - matMProd ks).det : ℤ) : ℚ) = 1 := by
    let Mq : Matrix (Fin 2) (Fin 2) ℚ := (matMProd ks).map (Int.cast : ℤ → ℚ)
    have hmap : ((1 - matMProd ks).det : ℚ) = (1 - Mq).det := by
      simp [Mq, Matrix.det_fin_two]
    have hmul : Mq * matP ks = 1 := matMProd_mul_matP ks
    have hfactor : (1 - Mq) * matP ks = -(1 - matP ks) := by
      rw [sub_mul, Matrix.one_mul, hmul]
      ext i j; simp
    have hdet_mul := congrArg Matrix.det hfactor
    rw [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin] at hdet_mul
    simp only [even_two, Even.neg_pow, one_pow, one_mul] at hdet_mul
    rw [det_matP, det_one_sub_matP] at hdet_mul
    have hD : denomD ks = (-1 : ℤ) ^ ks.length := (isUnimodular_iff_denomD ks).mp huni
    rw [hD] at hdet_mul
    push_cast at hdet_mul
    have hne : (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum ≠ 0 := by
      apply div_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      · positivity
    have h1 : (1 - Mq).det = 1 := mul_right_cancel₀ hne (by simpa using hdet_mul)
    rw [hmap, h1]
  exact_mod_cast hq

/-- Explicit Cayley-Hamilton inverse for unimodular `ks`:
`(1 - P) * ((-1)^L • Q) = 1`. -/
theorem one_sub_matP_mul_cayley_inv {ks : List ℕ} (huni : IsUnimodular ks) :
    (1 - matP ks) * (((-1 : ℚ) ^ ks.length) • matQQ ks) = 1 := by
  have htr : (matP ks).trace = 1 := by
    rw [trace_matP, huni]
    have h2 : (2 : ℚ) ^ ks.sum ≠ 0 := by positivity
    push_cast
    exact div_self h2
  have hdet : (matP ks).det = (-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum := det_matP ks
  have h2 : (2 : ℚ) ^ ks.sum ≠ 0 := by positivity
  have hQeq : matQQ ks = ((2 : ℚ) ^ ks.sum) • matP ks := by
    rw [matP, smul_smul, mul_inv_cancel₀ h2, one_smul]
  rw [hQeq, smul_smul, Matrix.mul_smul]
  have hCH : (1 - matP ks) * matP ks = (matP ks).det • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    have htr' : matP ks 0 0 + matP ks 1 1 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have hd : 1 - matP ks 0 0 = matP ks 1 1 := by linarith
    have ha : 1 - matP ks 1 1 = matP ks 0 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.det_fin_two,
        Fin.sum_univ_two, hd, ha] <;>
      ring
  rw [hCH, smul_smul, hdet]
  have hsign : ((-1 : ℚ) ^ ks.length) ^ 2 = 1 := by
    rw [sq, ← mul_pow]; simp
  have hcoeff : (-1 : ℚ) ^ ks.length * (2 : ℚ) ^ ks.sum *
      ((-1 : ℚ) ^ ks.length / (2 : ℚ) ^ ks.sum) = 1 := by
    field_simp [h2]
    exact hsign
  rw [hcoeff, one_smul]

/-- Bridge between iterating `stepOf pos` and `forwardWalkQ` along the actual halving pattern. -/
theorem stepOf_iterate_eq_forwardWalkQ (pos : Bool) {p : ℕ × ℕ} (hp : IsOddPair p) (n : ℕ) :
    (fun i : Fin 2 =>
      if i = 0 then (((stepOf pos)^[n] p).1 : ℚ) else (((stepOf pos)^[n] p).2 : ℚ)) =
      forwardWalkQ (halvingPatternOf pos p n) (signInt pos : ℚ)
        (fun i : Fin 2 => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) := by
  induction n generalizing p with
  | zero =>
    simp [halvingPatternOf, forwardWalkQ]
  | succ n ih =>
    have hpat : halvingPatternOf pos p (n + 1) =
        stepExpOf pos p :: halvingPatternOf pos (stepOf pos p) n := by
      unfold halvingPatternOf
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.iterate_zero_apply]
      congr 1
    rw [hpat, forwardWalkQ, Function.iterate_succ_apply]
    have hstep :
        forwardStepQ (stepExpOf pos p) (signInt pos : ℚ)
          (fun i : Fin 2 => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)) =
        (fun i : Fin 2 =>
          if i = 0 then ((stepOf pos p).1 : ℚ) else ((stepOf pos p).2 : ℚ)) := by
      rw [forwardStepQ_apply]
      have hmul := two_pow_stepExpOf_mul_next pos p
      have hcast := stepNumOf_cast_int pos hp
      have h2 : (2 : ℚ) ^ stepExpOf pos p ≠ 0 := by positivity
      have hne : (1 : Fin 2) ≠ 0 := by decide
      ext i
      fin_cases i
      · simp [stepOf_eq_pair, hne]
      · simp only [Fin.mk_one, hne, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hmulQ : (2 : ℚ) ^ stepExpOf pos p * ((stepOf pos p).2 : ℚ) =
            2 * (p.2 : ℚ) + (p.1 : ℚ) + (signInt pos : ℚ) := by
          have h1 : ((2 ^ stepExpOf pos p * (stepOf pos p).2 : ℕ) : ℤ) =
              2 * (p.2 : ℤ) + (p.1 : ℤ) + signInt pos := by
            rw [hmul, hcast]
          exact_mod_cast h1
        rw [← hmulQ, mul_div_cancel_left₀ _ h2]
    rw [hstep]
    exact ih (isOddPair_stepOf pos hp)

/-- Any cycle of `T_c` yields a fixed point of `forwardWalkQ` for its halving pattern. -/
theorem cycle_fixed_point_forwardWalkQ (pos : Bool) {L : ℕ} {p : ℕ × ℕ}
    (hcyc : IsCycleOf pos L p) :
    let v : Fin 2 → ℚ := fun i => if i = 0 then (p.1 : ℚ) else (p.2 : ℚ)
    (1 - matP (halvingPatternOf pos p L)).mulVec v =
      (signInt pos : ℚ) • transVecQ (halvingPatternOf pos p L) := by
  intro v
  have hwalk := stepOf_iterate_eq_forwardWalkQ pos hcyc.2.1 L
  rw [hcyc.2.2, forwardWalkQ_eq_affine] at hwalk
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  have hi := congrFun hwalk i
  change v i = (matP (halvingPatternOf pos p L)).mulVec v i +
    ((signInt pos : ℚ) • transVecQ (halvingPatternOf pos p L)) i at hi
  simp only [Pi.sub_apply]
  linarith

/-- Uniqueness of the cycle realizing a pattern `ks` whenever `D(ks) ≠ 0`. -/
theorem cycle_unique_of_denomD_ne_zero (pos : Bool) {L : ℕ} {p₁ p₂ : ℕ × ℕ}
    (h₁ : IsCycleOf pos L p₁) (h₂ : IsCycleOf pos L p₂)
    (hpat : halvingPatternOf pos p₁ L = halvingPatternOf pos p₂ L)
    (hD : denomD (halvingPatternOf pos p₁ L) ≠ 0) : p₁ = p₂ := by
  let ks := halvingPatternOf pos p₁ L
  let v₁ : Fin 2 → ℚ := fun i => if i = 0 then (p₁.1 : ℚ) else (p₁.2 : ℚ)
  let v₂ : Fin 2 → ℚ := fun i => if i = 0 then (p₂.1 : ℚ) else (p₂.2 : ℚ)
  have heq1 : (1 - matP ks).mulVec v₁ = (signInt pos : ℚ) • transVecQ ks :=
    cycle_fixed_point_forwardWalkQ pos h₁
  have heq2 : (1 - matP ks).mulVec v₂ = (signInt pos : ℚ) • transVecQ ks := by
    simpa [ks, hpat] using cycle_fixed_point_forwardWalkQ pos h₂
  have hdiff : (1 - matP ks).mulVec (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, heq1, heq2, sub_self]
  have hdet : (1 - matP ks).det ≠ 0 := by
    rw [det_one_sub_matP]
    apply div_ne_zero
    · exact_mod_cast hD
    · positivity
  have hmul_adj := congrArg (fun u => (1 - matP ks).adjugate.mulVec u) hdiff
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hmul_adj
  have hv : v₁ - v₂ = 0 := by
    ext i
    have hi := congrFun hmul_adj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet
  have h0 : (p₁.1 : ℚ) = (p₂.1 : ℚ) := by
    have := congrFun hv 0; simp [v₁, v₂] at this; linarith
  have h1 : (p₁.2 : ℚ) = (p₂.2 : ℚ) := by
    have := congrFun hv 1; simp [v₁, v₂] at this; linarith
  ext
  · exact_mod_cast h0
  · exact_mod_cast h1

private theorem sub_signInt_mod_two (pos : Bool) {k : ℕ} (hk : 1 ≤ k) (a b : ℤ) :
    ((2 : ℤ) ^ k * a - 2 * b - signInt pos) % 2 = 1 := by
  have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 (by omega)
  rcases h2k with ⟨t, ht⟩
  rw [ht]
  have hmul : 2 * t * a = 2 * (t * a) := by ring
  rw [hmul]
  generalize t * a = z
  cases pos <;> simp [signInt] <;> omega

/-- Given `u : Fin 2 → ℤ` with odd entries, every backward state along a valid pattern
has odd entries. -/
theorem backwardWalkZ_odd (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks)
    (u : Fin 2 → ℤ) (hu : ∀ i, u i % 2 = 1) :
    ∀ i, backwardWalkZ ks (signInt pos) u i % 2 = 1 := by
  induction ks with
  | nil => exact hu
  | cons k rest ih =>
    have hk : 1 ≤ k := hval k List.mem_cons_self
    have hrest : IsValidPattern rest := fun x hx => hval x (List.mem_cons_of_mem k hx)
    have hih := ih hrest
    intro i
    fin_cases i
    · simp only [backwardWalkZ, backwardStepZ]
      exact sub_signInt_mod_two pos hk _ _
    · simp only [backwardWalkZ, backwardStepZ]
      exact hih 0

theorem forwardWalk_matches_stepOf (pos : Bool) (ks : List ℕ) (hval : IsValidPattern ks)
    (u : Fin 2 → ℤ) (hu_odd : ∀ i, u i % 2 = 1)
    (hv_pos : ∀ i, 0 < backwardWalkZ ks (signInt pos) u i) :
    let v := backwardWalkZ ks (signInt pos) u
    let p : ℕ × ℕ := ((v 0).toNat, (v 1).toNat)
    IsOddPair p ∧
      halvingPatternOf pos p ks.length = ks ∧
      (stepOf pos)^[ks.length] p = ((u 0).toNat, (u 1).toNat) ∧
      (∀ i, 0 < u i) := by
  induction ks with
  | nil =>
    have h0 : 0 < u 0 := hv_pos 0
    have h1 : 0 < u 1 := hv_pos 1
    have ho0 : u 0 % 2 = 1 := hu_odd 0
    have ho1 : u 1 % 2 = 1 := hu_odd 1
    refine ⟨⟨by simp [backwardWalkZ]; omega, by simp [backwardWalkZ]; omega⟩, rfl, rfl, hv_pos⟩
  | cons k rest ih =>
    have hk : 1 ≤ k := hval k List.mem_cons_self
    have hrest_val : IsValidPattern rest := fun x hx => hval x (List.mem_cons_of_mem k hx)
    let v' : Fin 2 → ℤ := backwardWalkZ rest (signInt pos) u
    let v : Fin 2 → ℤ := backwardStepZ k (signInt pos) v'
    have hv_odd : ∀ i, v i % 2 = 1 := backwardWalkZ_odd pos (k :: rest) hval u hu_odd
    have hv'_odd : ∀ i, v' i % 2 = 1 := backwardWalkZ_odd pos rest hrest_val u hu_odd
    have hv'0 : v' 0 = v 1 := by simp [v, backwardStepZ]
    have hv'1_eq : (2 : ℤ) ^ k * v' 1 = 2 * v 1 + v 0 + signInt pos := by
      have h0 : v 0 = (2 : ℤ) ^ k * v' 1 - 2 * v' 0 - signInt pos := rfl
      rw [hv'0] at h0
      linarith
    have hv0_pos : 0 < v 0 := hv_pos 0
    have hv1_pos : 0 < v 1 := hv_pos 1
    have hsign_ge : -1 ≤ signInt pos := by cases pos <;> simp [signInt]
    have hv'0_pos : 0 < v' 0 := by rw [hv'0]; exact hv1_pos
    have hv'1_pos : 0 < v' 1 := by
      have h2k : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      nlinarith
    have hv'_pos : ∀ i, 0 < v' i := fun i => by fin_cases i; exact hv'0_pos; exact hv'1_pos
    obtain ⟨hp'_odd, hpat', hiter', hu_pos⟩ := ih hrest_val hv'_pos
    let p : ℕ × ℕ := ((v 0).toNat, (v 1).toNat)
    let p' : ℕ × ℕ := ((v' 0).toNat, (v' 1).toNat)
    have hp_odd : IsOddPair p := by
      have h0 := hv_odd 0; have h1 := hv_odd 1
      exact ⟨by simp only [p]; omega, by simp only [p]; omega⟩
    have hnum_eq : stepNumOf pos p = 2 ^ k * (v' 1).toNat := by
      have hcast := stepNumOf_cast_int pos hp_odd
      have hInt : (stepNumOf pos p : ℤ) = ((2 ^ k * (v' 1).toNat : ℕ) : ℤ) := by
        rw [hcast]
        push_cast
        simp only [p, Int.toNat_of_nonneg (le_of_lt hv0_pos),
          Int.toNat_of_nonneg (le_of_lt hv1_pos), Int.toNat_of_nonneg (le_of_lt hv'1_pos)]
        exact hv'1_eq.symm
      exact_mod_cast hInt
    have hv'1_mod : (v' 1).toNat % 2 = 1 := by
      have := hv'_odd 1; omega
    obtain ⟨hexp, hstep⟩ := stepOf_and_exp_of_eq pos hnum_eq hv'1_mod
    have hstep_p' : stepOf pos p = p' := by
      rw [hstep]
      simp [p, p', hv'0]
    have hpat : halvingPatternOf pos p (rest.length + 1) = k :: rest := by
      unfold halvingPatternOf
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Function.iterate_zero_apply, hexp]
      congr 1
      have hmap : (List.range rest.length).map
          (fun x => stepExpOf pos ((stepOf pos)^[x + 1] p)) =
          halvingPatternOf pos p' rest.length := by
        unfold halvingPatternOf
        refine List.map_congr_left fun j _ => ?_
        rw [Function.iterate_succ_apply, hstep_p']
      exact hmap.trans hpat'
    refine ⟨hp_odd, hpat, ?_, hu_pos⟩
    change (stepOf pos)^[rest.length + 1] p = ((u 0).toNat, (u 1).toNat)
    rw [Function.iterate_succ_apply, hstep_p']
    exact hiter'

/-- **Theorem 1(2) (Unimodular Cycle Criterion):**
If `L ≥ 2` and `ks` is a valid, primitive, unimodular pattern of length `L`, then letting
`pos := decide (Even L)` (so `T_{+1}` for even `L`, `T_{-1}` for odd `L`), there exists a
UNIQUE pair `p : ℕ × ℕ` forming a primitive cycle of `stepOf pos` of length `L` with exact
halving pattern `ks`. -/
theorem unimodular_criterion {ks : List ℕ} (hL : 2 ≤ ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    let pos : Bool := decide (Even ks.length)
    ∃! p : ℕ × ℕ, IsPrimitiveCycleOf pos ks.length p ∧ halvingPatternOf pos p ks.length = ks := by
  intro pos
  have hsign : signInt pos = (-1 : ℤ) ^ ks.length := by
    by_cases hev : Even ks.length
    · simp [pos, hev, signInt, Even.neg_one_pow hev]
    · have hodd : Odd ks.length := Nat.not_even_iff_odd.mp hev
      simp [pos, hev, signInt, Odd.neg_one_pow hodd]
  -- Step 1: Construct the unique integral fixed point `v0 ∈ ℤ^2` of `backwardWalkZ ks c`
  let A : Matrix (Fin 2) (Fin 2) ℤ := 1 - matMProd ks
  have hdetA : A.det = 1 := det_one_sub_matMProd_of_unimodular huni
  let v0 : Fin 2 → ℤ := A.adjugate.mulVec (backwardTransZ ks (signInt pos))
  have hA_v0 : A.mulVec v0 = backwardTransZ ks (signInt pos) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdetA, one_smul, Matrix.one_mulVec]
  have hback_fix : backwardWalkZ ks (signInt pos) v0 = v0 := by
    rw [backwardWalkZ_eq_affine]
    ext i
    have hi := congrFun hA_v0 i
    simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    linarith
  -- Step 2: Every entry of `v0` is odd
  have hv0_odd : ∀ i, v0 i % 2 = 1 := by
    match hks : ks with
    | [] => simp at hL
    | [_] => simp at hL
    | k₁ :: k₂ :: rest =>
      have hk1 : 1 ≤ k₁ := hval k₁ (by simp)
      have hk2 : 1 ≤ k₂ := hval k₂ (by simp)
      let u1 : Fin 2 → ℤ := backwardWalkZ (k₂ :: rest) (signInt pos) v0
      let u2 : Fin 2 → ℤ := backwardWalkZ rest (signInt pos) v0
      have h1 : backwardStepZ k₁ (signInt pos) u1 = v0 := by
        simpa [hks, backwardWalkZ, u1] using hback_fix
      have h2 : backwardStepZ k₂ (signInt pos) u2 = u1 := rfl
      have hv0_0_odd : v0 0 % 2 = 1 := by
        have h := congrFun h1 0
        simp only [backwardStepZ, Matrix.cons_val_zero] at h
        rw [← h]
        exact sub_signInt_mod_two pos hk1 _ _
      have hu1_0_odd : u1 0 % 2 = 1 := by
        have h := congrFun h2 0
        simp only [backwardStepZ, Matrix.cons_val_zero] at h
        rw [← h]
        exact sub_signInt_mod_two pos hk2 _ _
      have hv0_1_odd : v0 1 % 2 = 1 := by
        have h := congrFun h1 1
        simp only [backwardStepZ, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
        rw [← h]
        exact hu1_0_odd
      intro i
      fin_cases i
      · exact hv0_0_odd
      · exact hv0_1_odd
  -- Step 3: Strict positivity of `v0` via Cayley-Hamilton inverse
  let v0Q : Fin 2 → ℚ := fun i => (v0 i : ℚ)
  have hfwd_fix : forwardWalkQ ks (signInt pos : ℚ) v0Q = v0Q := by
    have h := forwardWalkQ_backwardWalkZ ks (signInt pos) v0
    simpa [hback_fix, v0Q] using h
  have hlin : (1 - matP ks).mulVec v0Q = (signInt pos : ℚ) • transVecQ ks := by
    rw [forwardWalkQ_eq_affine] at hfwd_fix
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have hi := congrFun hfwd_fix i
    simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply]
    linarith
  have hv0Q_eq : v0Q = (matQQ ks).mulVec (transVecQ ks) := by
    let invM : Matrix (Fin 2) (Fin 2) ℚ := ((-1 : ℚ) ^ ks.length) • matQQ ks
    have hinv_left : invM * (1 - matP ks) = 1 := by
      have hcomm : invM * (1 - matP ks) = (1 - matP ks) * invM := by
        have hQ : matQQ ks * matP ks = matP ks * matQQ ks := by
          simp [matP]
        simp only [invM, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
          Matrix.mul_one, Matrix.one_mul, hQ]
      rw [hcomm]
      exact one_sub_matP_mul_cayley_inv huni
    have hmul := congrArg (fun u => invM.mulVec u) hlin
    rw [Matrix.mulVec_mulVec, hinv_left, Matrix.one_mulVec] at hmul
    rw [hmul]
    simp only [invM, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    have hsignQ : (signInt pos : ℚ) = (-1 : ℚ) ^ ks.length := by exact_mod_cast hsign
    rw [hsignQ, ← mul_pow]
    simp
  have hv0_pos : ∀ i, 0 < v0 i := by
    intro i
    have hposQ : (0 : ℚ) < (v0 i : ℚ) := by
      change 0 < v0Q i
      rw [hv0Q_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h00 := matQQ_pos hL i 0
      have h01 := matQQ_pos hL i 1
      have ht0 := transVecQ_pos hL 0
      have ht1 := transVecQ_pos hL 1
      positivity
    exact_mod_cast hposQ
  -- Step 4: Forward walk matches `stepOf pos` and has minimal period `ks.length`
  have hwalk := forwardWalk_matches_stepOf pos ks hval v0 hv0_odd (by simpa [hback_fix] using hv0_pos)
  simp only [hback_fix] at hwalk
  rcases hwalk with ⟨hp_odd, hpat, hiter, _⟩
  let p : ℕ × ℕ := ((v0 0).toNat, (v0 1).toNat)
  have hcyc : IsCycleOf pos ks.length p := ⟨by omega, hp_odd, hiter⟩
  have hget : ∀ m (hm : m < ks.length), ks[m] = stepExpOf pos ((stepOf pos)^[m] p) := by
    intro m hm
    have h1 := List.getElem_of_eq hpat.symm hm
    rw [h1, halvingPatternOf_getElem pos p ks.length m hm]
  have hprim_cyc : IsPrimitiveCycleOf pos ks.length p := by
    refine ⟨hcyc, fun d hd0 hdL hfix => ?_⟩
    have hrot : ks.rotate d = ks := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      rw [List.getElem_rotate, hget _ (Nat.mod_lt _ (by omega)), hget j hj2]
      have hmod : (stepOf pos)^[(j + d) % ks.length] p = (stepOf pos)^[j] p := by
        have hstep_mod : ∀ n, (stepOf pos)^[n % ks.length] p = (stepOf pos)^[n] p := by
          intro n
          have hdiv := Nat.div_add_mod n ks.length
          have hper : ∀ q, (stepOf pos)^[ks.length * q] p = p := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hiter]
          conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hper]
        rw [hstep_mod (j + d), Function.iterate_add_apply, hfix]
      rw [hmod]
    exact hprim.2 d hdL hd0 hrot
  refine ⟨p, ⟨hprim_cyc, hpat⟩, ?_⟩
  intro q ⟨hq_prim, hq_pat⟩
  have hDne : denomD (halvingPatternOf pos q ks.length) ≠ 0 := by
    rw [hq_pat, (isUnimodular_iff_denomD ks).mp huni]
    exact pow_ne_zero _ (by norm_num)
  exact cycle_unique_of_denomD_ne_zero pos hq_prim.1 hcyc (hq_pat.trans hpat.symm) hDne

/-- Specialized Theorem 1(2) for even `L ≥ 2` (`T_{+1}`). -/
theorem unimodular_criterion_even {ks : List ℕ} (hL : 2 ≤ ks.length) (hev : Even ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ, IsPrimitiveCycle ks.length p ∧ halvingPatternOf true p ks.length = ks := by
  simpa [hev] using unimodular_criterion hL hval hprim huni

/-- Specialized Theorem 1(2) for odd `L ≥ 3` (`T_{-1}`). -/
theorem unimodular_criterion_odd {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (hval : IsValidPattern ks) (hprim : IsPrimitivePattern ks) (huni : IsUnimodular ks) :
    ∃! p : ℕ × ℕ,
      IsPrimitiveMirrorCycle ks.length p ∧ halvingPatternOf false p ks.length = ks := by
  have hnev : ¬ Even ks.length := Nat.not_even_iff_odd.mpr hodd
  simpa [hnev] using unimodular_criterion (by omega) hval hprim huni

/-- When `L ≥ 3` is odd and `ks` is unimodular, the unique rational solution for `T_{+1}` is
strictly negative, so NO positive odd cycle of `T_{+1}` has halving pattern `ks`. -/
theorem unimodular_odd_no_pos_cycle {ks : List ℕ} (hL : 3 ≤ ks.length) (hodd : Odd ks.length)
    (huni : IsUnimodular ks) {p : ℕ × ℕ} (hcyc : IsCycle ks.length p) :
    halvingPatternOf true p ks.length ≠ ks := by
  intro hpat
  have hlin := cycle_fixed_point_forwardWalkQ true hcyc
  rw [hpat] at hlin
  simp only [signInt, ↓reduceIte, Int.cast_one, one_smul] at hlin
  let invM : Matrix (Fin 2) (Fin 2) ℚ := ((-1 : ℚ) ^ ks.length) • matQQ ks
  have hinv_left : invM * (1 - matP ks) = 1 := by
    have hcomm : invM * (1 - matP ks) = (1 - matP ks) * invM := by
      have hQ : matQQ ks * matP ks = matP ks * matQQ ks := by
        simp [matP]
      simp only [invM, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul,
        Matrix.mul_one, Matrix.one_mul, hQ]
    rw [hcomm]
    exact one_sub_matP_mul_cayley_inv huni
  have hmul := congrArg (fun u => invM.mulVec u) hlin
  rw [Matrix.mulVec_mulVec, hinv_left, Matrix.one_mulVec] at hmul
  have h0 := congrFun hmul 0
  simp only [invM, Odd.neg_one_pow hodd, neg_smul, one_smul, Matrix.neg_mulVec,
    Pi.neg_apply, ↓reduceIte] at h0
  have hpos : 0 < (matQQ ks).mulVec (transVecQ ks) 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h00 := matQQ_pos (by omega : 2 ≤ ks.length) 0 0
    have h01 := matQQ_pos (by omega : 2 ≤ ks.length) 0 1
    have ht0 := transVecQ_pos (by omega : 2 ≤ ks.length) 0
    have ht1 := transVecQ_pos (by omega : 2 ≤ ks.length) 1
    positivity
  have hp0 : (0 : ℚ) ≤ (p.1 : ℚ) := Nat.cast_nonneg _
  linarith

/-! ### Part 3: Conjecture Consequences -/

/-- The combinatorial sufficient form of Conjecture 6(1) implies Conjecture 6(1). -/
theorem combinatorial_implies_even_loops :
    C04CombinatorialConjecture → C04EvenLoopsConjecture := by
  intro hcomb L hev hL
  obtain ⟨ks, hlen, hval, hprim, huni⟩ := hcomb L hev hL
  subst hlen
  obtain ⟨p, ⟨hcyc, _⟩, _⟩ := unimodular_criterion_even (by omega) hev hval hprim huni
  exact ⟨p.1, p.2, hcyc⟩

/-- Conjecture 6(1) implies `T_{+1}` has infinitely many distinct primitive cycles. -/
theorem even_loops_implies_infinite_cycles :
    C04EvenLoopsConjecture → {p : ℕ × ℕ | ∃ L, IsPrimitiveCycle L p}.Infinite := by
  intro hconj
  have hex : ∀ n : ℕ, ∃ p : ℕ × ℕ, IsPrimitiveCycle (2 * n + 12) p := by
    intro n
    obtain ⟨a, b, hp⟩ := hconj (2 * n + 12) ⟨n + 6, by omega⟩ (by omega)
    exact ⟨(a, b), hp⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hf n).2 (2 * m + 12) (by omega) (by omega) (hmn ▸ (hf m).1.2.2)
    · exact (hf m).2 (2 * n + 12) (by omega) (by omega) (hmn.symm ▸ (hf n).1.2.2)
  refine Set.infinite_of_injective_forall_mem hinj fun n => ⟨2 * n + 12, hf n⟩

end C04EvenLoops
