/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import C04EvenLoops.Witness12AndSmall

import Mathlib.Tactic

/-!
# Proposition 4 (Complete Unimodular Census for Even `L ≤ 12`) in Pure-Kernel Lean 4

Upgrades the entire complete unimodular search of Proposition 4 from external Python DFS to
**100% pure-kernel Lean 4** (standard axioms only, default kernel options):

1. **Monotonicity of `I_L(k) / 2^S` (`indepSetSum_mono`, `unimodular_trace_lower_bound`):**
   If `ks₁ ≤ ks₂` coordinatewise and `IsUnimodular ks₂`, then `2 ^ ks₁.sum ≤ traceNat ks₁`.
2. **Rotational symmetry (`exists_rotate_last_max`):**
   Every nonempty pattern has a cyclic shift whose final entry is maximal.
3. **Verified monotone-pruned exact DFS (`dfsCheck`, `dfsLoop`, `dfsCheck_sound`):**
   Combined with Theorem 2(3) (`S ≤ L + lucas L - 1`), yields unconditional classification
   theorems over ALL valid patterns `ks ∈ ℤ_{≥ 1}^L` (with no external cap assumption!):
   - `no_unimodular_L2`, `no_unimodular_L4`, `no_unimodular_L6`, `no_unimodular_L8`,
     `no_unimodular_L10`, and `no_unimodular_even_le_10`: zero valid unimodular patterns
     (`IsValidPattern`, strictly positive exponents `k_j ≥ 1`) at even `L ∈ {2, 4, 6, 8, 10}`.
   - `unimodular_L12_classification`: EVERY valid unimodular pattern (`IsValidPattern`,
     `k_j ≥ 1`) of length `12` is a cyclic rotation of either
     `k12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]` or its reversal twin
     `k12Rev = [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1]`.
   - `unimodular_cycles_L12_exact`: there are **exactly two** unimodular 12-cycles of `T_{+1}`
     up to cyclic orbit shift: the cycles of `(768247, 3121313)` and `(1102001, 4297121)`.
-/

@[expose] public section

namespace C04EvenLoops

/-! ### 1. Monotonicity Pruning & Rotational Symmetry -/

/-- Monotonicity of `I_L(k) / 2^S` in pure `ℕ`: if `k₁ ≤ k₂` coordinatewise, then
`I_L(k₂) * 2^{S₁} ≤ I_L(k₁) * 2^{S₂}`. -/
theorem indepSetSum_mono {L : ℕ} (_hL : 2 ≤ L) {k₁ k₂ : Fin L → ℕ}
    (hle : ∀ j, k₁ j ≤ k₂ j) :
    indepSetSum L k₂ * 2 ^ (∑ j : Fin L, k₁ j) ≤
      indepSetSum L k₁ * 2 ^ (∑ j : Fin L, k₂ j) := by
  unfold indepSetSum
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun I hI => ?_
  rw [← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hs1 : (∑ j ∈ I, k₁ j) + (∑ j ∈ Iᶜ, k₁ j) = ∑ j : Fin L, k₁ j :=
    Finset.sum_add_sum_compl I k₁
  have hs2 : (∑ j ∈ I, k₂ j) + (∑ j ∈ Iᶜ, k₂ j) = ∑ j : Fin L, k₂ j :=
    Finset.sum_add_sum_compl I k₂
  have hcompl_le : (∑ j ∈ Iᶜ, k₁ j) ≤ ∑ j ∈ Iᶜ, k₂ j :=
    Finset.sum_le_sum fun j _ => hle j
  omega

/-- Pruning inequality: if `ks₁ ≤ ks₂` coordinatewise (same length `≥ 2`) and `ks₂` is
unimodular, then `2 ^ ks₁.sum ≤ traceNat ks₁`. -/
theorem unimodular_trace_lower_bound {ks₁ ks₂ : List ℕ}
    (hL : 2 ≤ ks₁.length) (hlen : ks₁.length = ks₂.length)
    (hle : ∀ i (hi : i < ks₁.length), ks₁[i] ≤ ks₂[i]'(hlen ▸ hi))
    (huni : IsUnimodular ks₂) :
    2 ^ ks₁.sum ≤ traceNat ks₁ := by
  let L := ks₁.length
  let k₁ : Fin L → ℕ := fun j => ks₁[j.val]
  let k₂ : Fin L → ℕ := fun j => ks₂[j.val]'(hlen ▸ j.isLt)
  have hof1 : List.ofFn k₁ = ks₁ := List.ofFn_getElem
  have hof2 : List.ofFn k₂ = ks₂ := by
    refine List.ext_getElem (by simp [L, hlen]) fun i hi1 hi2 => ?_
    simp [k₂]
  have hsum1 : ∑ j : Fin L, k₁ j = ks₁.sum := by rw [← List.sum_ofFn, hof1]
  have hsum2 : ∑ j : Fin L, k₂ j = ks₂.sum := by rw [← List.sum_ofFn, hof2]
  have htr1 : indepSetSum L k₁ = traceNat ks₁ := by
    have hZ : (indepSetSum L k₁ : ℤ) = (traceNat ks₁ : ℤ) := by
      rw [← trace_matQ_eq_indepSetSum hL k₁, hof1, ← traceNat_eq]
    exact_mod_cast hZ
  have htr2 : indepSetSum L k₂ = 2 ^ ks₂.sum := by
    have hZ : (indepSetSum L k₂ : ℤ) = (2 ^ ks₂.sum : ℕ) := by
      rw [← trace_matQ_eq_indepSetSum hL k₂, hof2]
      exact_mod_cast huni
    exact_mod_cast hZ
  have hmono := indepSetSum_mono hL (fun j => hle j.val j.isLt)
  rw [hsum1, hsum2, htr1, htr2] at hmono
  have hpos : 0 < 2 ^ ks₂.sum := Nat.pos_of_ne_zero (by positivity)
  rw [mul_comm (2 ^ ks₂.sum) (2 ^ ks₁.sum)] at hmono
  exact Nat.le_of_mul_le_mul_right hmono hpos

/-- Every nonempty list has a cyclic shift whose last element is maximal among all entries. -/
theorem exists_rotate_last_max {ks : List ℕ} (hne : ks ≠ []) :
    ∃ r < ks.length, ∃ pre : List ℕ, ∃ kLast : ℕ,
      ks.rotate r = pre ++ [kLast] ∧ ∀ x ∈ pre, x ≤ kLast := by
  have hpos : 0 < ks.length := List.length_pos_of_ne_nil hne
  -- Pick `i0 : Fin ks.length` maximizing `ks[i0.val]`
  have huniv : (Finset.univ : Finset (Fin ks.length)).Nonempty :=
    ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin ks.length => ks[j.val]) huniv
  let r : ℕ := (i0.val + 1) % ks.length
  have hr : r < ks.length := Nat.mod_lt _ hpos
  let ks' := ks.rotate r
  have hlen' : ks'.length = ks.length := List.length_rotate ks r
  have hne' : ks' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'; omega
  let pre := ks'.dropLast
  let kLast := ks'.getLast hne'
  have hsplit : ks' = pre ++ [kLast] := (List.dropLast_append_getLast hne').symm
  have hkLast_eq : kLast = ks[i0.val] := by
    have h1 : kLast = ks'[ks'.length - 1]'(by omega) := List.getLast_eq_getElem hne'
    rw [h1]
    have h2 : ks'[ks'.length - 1]'(by omega) = ks[(ks.length - 1 + r) % ks.length]'(Nat.mod_lt _ hpos) := by
      simp [ks', hlen']
    rw [h2]
    congr 1
    have hmod : (ks.length - 1 + (i0.val + 1) % ks.length) % ks.length = i0.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : ks.length - 1 + (i0.val + 1) = i0.val + ks.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    exact hmod
  refine ⟨r, hr, pre, kLast, hsplit, fun x hx => ?_⟩
  have hx' : x ∈ ks' := by rw [hsplit]; exact List.mem_append_left _ hx
  have hx_ks : x ∈ ks := (List.rotate_perm ks r).subset hx'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_ks
  rw [hkLast_eq]
  exact hi0_max ⟨j, hj⟩ (Finset.mem_univ _)

/-! ### 2. Verified Monotone-Pruned Unimodular DFS Engine -/

/-- Precomputed power `N_1 ^ r` as `Mat2Nat`. -/
def matPowN1 : ℕ → Mat2Nat
  | 0 => ⟨1, 0, 0, 1⟩
  | r + 1 => matMulNkNat 1 (matPowN1 r)

theorem matPowN1_eq_matProdNat (r : ℕ) :
    matPowN1 r = matProdNat (List.replicate r 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [matPowN1, ih, List.replicate_succ']
    unfold matProdNat
    -- Show `matProdNatAux acc (l ++ [k]) = matMulNkNat k (matProdNatAux acc l)`
    have hcat : ∀ (l : List ℕ) (acc : Mat2Nat) (k : ℕ),
        matProdNatAux acc (l ++ [k]) = matMulNkNat k (matProdNatAux acc l) := by
      intro l
      induction l with
      | nil => intro acc k; rfl
      | cons a t iht => intro acc k; exact iht (matMulNkNat a acc) k
    exact (hcat (List.replicate r 1) ⟨1, 0, 0, 1⟩ 1).symm

theorem matProdNat_append (l₁ l₂ : List ℕ) :
    matProdNat (l₁ ++ l₂) = matMulNat (matProdNat l₂) (matProdNat l₁) := by
  have hM : (matProdNat (l₁ ++ l₂)).toMatrix = (matMulNat (matProdNat l₂) (matProdNat l₁)).toMatrix := by
    rw [matProdNat_toMatrix, matMulNat_toMatrix, matProdNat_toMatrix, matProdNat_toMatrix, matQ_append]
  cases h1 : matProdNat (l₁ ++ l₂) with
  | mk a1 b1 c1 d1 =>
    cases h2 : matMulNat (matProdNat l₂) (matProdNat l₁) with
    | mk a2 b2 c2 d2 =>
      rw [h1, h2] at hM
      have ha : a1 = a2 := by
        have h := congrFun (congrFun hM 0) 0
        simpa [Mat2Nat.toMatrix] using h
      have hb : b1 = b2 := by
        have h := congrFun (congrFun hM 0) 1
        simpa [Mat2Nat.toMatrix] using h
      have hc : c1 = c2 := by
        have h := congrFun (congrFun hM 1) 0
        simpa [Mat2Nat.toMatrix] using h
      have hd : d1 = d2 := by
        have h := congrFun (congrFun hM 1) 1
        simpa [Mat2Nat.toMatrix] using h
      subst ha hb hc hd; rfl

theorem matProdNat_concat (l : List ℕ) (k : ℕ) :
    matProdNat (l ++ [k]) = matMulNkNat k (matProdNat l) := by
  have hcat : ∀ (xs : List ℕ) (acc : Mat2Nat),
      matProdNatAux acc (xs ++ [k]) = matMulNkNat k (matProdNatAux acc xs) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons a t ih => intro acc; exact ih (matMulNkNat a acc)
  exact hcat l ⟨1, 0, 0, 1⟩

/-- Bounded-fuel 2-adic valuation for exact power-of-2 recovery in O(1) last-step solve. -/
def v2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m > 1 ∧ m % 2 = 0 then 1 + v2Fuel fuel (m / 2) else 0

theorem v2Fuel_two_pow : ∀ (fuel k : ℕ), k ≤ fuel → v2Fuel fuel (2 ^ k) = k
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | fuel + 1, 0, _ => by simp [v2Fuel]
  | fuel + 1, k + 1, h => by
    have hgt : 2 ^ (k + 1) > 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hev : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    unfold v2Fuel
    simp only [hgt, hev, and_self, ↓reduceIte, hdiv, v2Fuel_two_pow fuel k (by omega)]
    omega

/-- Threshold-safe `2^e` in pure `ℕ` keeping every exponent `≤ 200` for `e ≤ 400`,
so kernel reduction stays strictly below Lean's default exponentiation threshold `256`. -/
def pow2Safe (e : ℕ) : ℕ :=
  if e ≤ 200 then 2 ^ e else 2 ^ 200 * 2 ^ (e - 200)

theorem pow2Safe_eq (e : ℕ) : pow2Safe e = 2 ^ e := by
  unfold pow2Safe
  by_cases h : e ≤ 200
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have he : 200 + (e - 200) = e := by omega
    rw [← Nat.pow_add 2 200 (e - 200), he]

/-- O(1) exact unimodularity check at depth `L - 1`: checks whether the unique candidate `kLast`
solving `tr(N_{kLast} * q) = 2^{s + kLast}` (with `curMax ≤ kLast` and `s + kLast ≤ smax`)
belongs to `allowed`. -/
def checkLastUnimodular (revPre : List ℕ) (q : Mat2Nat) (s curMax smax : ℕ)
    (allowed : List (List ℕ)) : Bool :=
  let powS := pow2Safe s
  if q.c < powS then
    let denom := powS - q.c
    let num := q.b + 2 * q.d
    if num % denom == 0 then
      let ratio := num / denom
      let kCand := v2Fuel smax ratio
      if pow2Safe kCand == ratio && 1 ≤ kCand && curMax ≤ kCand && s + kCand ≤ smax then
        allowed.contains (revPre.reverse ++ [kCand])
      else
        true
    else
      true
  else
    -- If `q.c ≥ 2^s`, then `q.c * 2^kLast ≥ 2^{s + kLast}`, so unimodularity requires `q.b + 2*q.d = 0`
    q.b + 2 * q.d > 0

theorem checkLastUnimodular_sound {revPre : List ℕ} {q : Mat2Nat} {s curMax smax kLast : ℕ}
    {allowed : List (List ℕ)}
    (hq : q = matProdNat revPre.reverse) (hs : s = revPre.sum)
    (hk1 : 1 ≤ kLast) (hmax : curMax ≤ kLast) (hcap : s + kLast ≤ smax)
    (huni : IsUnimodular (revPre.reverse ++ [kLast]))
    (hchk : checkLastUnimodular revPre q s curMax smax allowed = true) :
    (revPre.reverse ++ [kLast]) ∈ allowed := by
  have htr : traceNat (revPre.reverse ++ [kLast]) = 2 ^ (s + kLast) := by
    have h1 := (isUnimodularBool_iff _).mpr huni
    simp only [isUnimodularBool, beq_iff_eq, List.sum_append, List.sum_cons, List.sum_nil,
      add_zero, List.sum_reverse] at h1
    rw [← hs] at h1
    exact h1
  have htr_exp : traceNat (revPre.reverse ++ [kLast]) = q.c * 2 ^ kLast + (q.b + 2 * q.d) := by
    unfold traceNat
    rw [matProdNat_concat, ← hq]
    simp only [matMulNkNat]
  rw [htr_exp] at htr
  dsimp only [checkLastUnimodular] at hchk
  simp only [pow2Safe_eq] at hchk
  by_cases hlt : q.c < 2 ^ s
  · simp only [hlt, ↓reduceIte] at hchk
    have hmul : q.b + 2 * q.d = (2 ^ s - q.c) * 2 ^ kLast := by
      have hpow : 2 ^ (s + kLast) = 2 ^ s * 2 ^ kLast := pow_add 2 s kLast
      rw [hpow] at htr
      have hsub : (2 ^ s - q.c) * 2 ^ kLast = 2 ^ s * 2 ^ kLast - q.c * 2 ^ kLast :=
        Nat.sub_mul (2 ^ s) q.c (2 ^ kLast)
      omega
    have hdvd : (q.b + 2 * q.d) % (2 ^ s - q.c) = 0 := by
      rw [hmul, Nat.mul_mod_right]
    have hratio : (q.b + 2 * q.d) / (2 ^ s - q.c) = 2 ^ kLast := by
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    have hkCand : v2Fuel smax (2 ^ kLast) = kLast :=
      v2Fuel_two_pow smax kLast (by omega)
    rw [hdvd] at hchk
    simp only [beq_self_eq_true, ↓reduceIte] at hchk
    rw [hratio, hkCand] at hchk
    simp only [beq_self_eq_true, hk1, hmax, hcap, decide_true, Bool.and_self, ↓reduceIte,
      List.contains_eq_mem, decide_eq_true_eq] at hchk
    exact hchk
  · simp only [hlt, ↓reduceIte] at hchk
    -- `q.c ≥ 2^s` and `q.b + 2*q.d > 0` contradicts `htr`
    have hpos : 0 < q.b + 2 * q.d := by simpa using hchk
    have hpow : 2 ^ (s + kLast) = 2 ^ s * 2 ^ kLast := pow_add 2 s kLast
    have hge : 2 ^ s * 2 ^ kLast ≤ q.c * 2 ^ kLast := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Monotonicity + sum-cap pruning predicate at coordinate value `k`. -/
def isPruned (rem : ℕ) (q tail : Mat2Nat) (s curMax smax k : ℕ) : Bool :=
  let newMax := max curMax k
  if s + k + rem + newMax > smax then
    true
  else
    let nq := matMulNkNat k q
    let u := matMulNat tail nq
    u.c * pow2Safe newMax + u.b + 2 * u.d < pow2Safe (s + k + rem + newMax)

/-- Binary-tree range scan over `[lo, lo + 2 ^ depth)` (stack depth `≤ depth`), checking
pruning only on each right half. -/
def dfsLive (stepFn : List ℕ → Mat2Nat → ℕ → ℕ → Bool) :
    ℕ → ℕ → List ℕ → Mat2Nat → Mat2Nat → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, revPre, q, _, s, curMax, _, lo =>
    stepFn (lo :: revPre) (matMulNkNat lo q) (s + lo) (max curMax lo)
  | d + 1, rem, revPre, q, tail, s, curMax, smax, lo =>
    let mid := lo + 2 ^ d
    dfsLive stepFn d rem revPre q tail s curMax smax lo &&
      (if isPruned rem q tail s curMax smax mid then true
       else dfsLive stepFn d rem revPre q tail s curMax smax mid)

/-- Exponentially galloping scan over `k ≥ lo` in exponentially growing blocks of sizes
`2^d, 2^(d+1), ...` (`stages = 9, d = 0` covers `511` consecutive values at stack depth `≤ 9`). -/
def dfsGallop (stepFn : List ℕ → Mat2Nat → ℕ → ℕ → Bool) :
    ℕ → ℕ → List ℕ → Mat2Nat → Mat2Nat → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | stages' + 1, rem, revPre, q, tail, s, curMax, smax, lo, d =>
    if isPruned rem q tail s curMax smax lo then
      true
    else
      dfsLive stepFn d rem revPre q tail s curMax smax lo &&
        dfsGallop stepFn stages' rem revPre q tail s curMax smax (lo + 2 ^ d) (d + 1)

/-- Monotone-pruned DFS checking that every valid unimodular completion of length `left ≥ 1`
(with last entry maximal and total sum `≤ smax`) lies in `allowed`.
Uses exponentially galloping binary range search (stack depth `O(L log smax) ≤ 50`). -/
def dfsCheck : ℕ → List ℕ → Mat2Nat → ℕ → ℕ → ℕ → List (List ℕ) → Bool
  | 0, _, _, _, _, _, _ => false
  | 1, revPre, q, s, curMax, smax, allowed =>
    checkLastUnimodular revPre q s curMax smax allowed
  | rem + 2, revPre, q, s, curMax, smax, allowed =>
    let tail := matPowN1 rem
    dfsGallop (fun rp nq ns nm => dfsCheck (rem + 1) rp nq ns nm smax allowed)
      9 rem revPre q tail s curMax smax 1 0

/-- Convenience wrapper running `dfsGallop` from `k ≥ k0` with `dfsCheck (rem + 1)`. -/
def dfsLoopFrom (rem : ℕ) (revPre : List ℕ) (q tail : Mat2Nat) (s curMax smax : ℕ)
    (allowed : List (List ℕ)) (k0 : ℕ) : Bool :=
  dfsGallop (fun rp nq ns nm => dfsCheck (rem + 1) rp nq ns nm smax allowed)
    9 rem revPre q tail s curMax smax k0 0

/-- Pruning soundness: if `isPruned` returns `true` at `k0`, then NO valid unimodular
completion `(k :: rest)` with `k0 ≤ k` and maximal last entry exists within sum cap `smax`. -/
private theorem isPruned_sound {rem : ℕ} {revPre : List ℕ} {q : Mat2Nat}
    {s curMax smax k0 k : ℕ} {rest : List ℕ}
    (hq : q = matProdNat revPre.reverse) (hs : s = revPre.sum)
    (hk0k : k0 ≤ k) (hlen : rest.length = rem + 1)
    (hval : IsValidPattern (k :: rest))
    (hmax : ∀ hne : (k :: rest) ≠ [],
      curMax ≤ (k :: rest).getLast hne ∧ ∀ x ∈ (k :: rest), x ≤ (k :: rest).getLast hne)
    (hcap : s + (k :: rest).sum ≤ smax)
    (huni : IsUnimodular (revPre.reverse ++ (k :: rest)))
    (hpr : isPruned rem q (matPowN1 rem) s curMax smax k0 = true) : False := by
  have hne : (k :: rest) ≠ [] := List.cons_ne_nil _ _
  have hne_r : rest ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨hcurMax_le, hall_le⟩ := hmax hne
  let kLast := (k :: rest).getLast hne
  have hkLast_eq : kLast = rest.getLast hne_r := List.getLast_cons hne_r
  have hk_le_last : k ≤ kLast := hall_le k List.mem_cons_self
  have hnewMax_le : max curMax k0 ≤ kLast := max_le hcurMax_le (le_trans hk0k hk_le_last)
  have hrest_sum : rem + kLast ≤ rest.sum := by
    have hsplit := (List.dropLast_append_getLast hne_r).symm
    have hdl_len : rest.dropLast.length = rem := by
      rw [List.length_dropLast, hlen]; omega
    have hdl_val : IsValidPattern rest.dropLast := fun x hx => by
      have hx' : x ∈ rest := by rw [hsplit]; exact List.mem_append_left _ hx
      exact hval x (List.mem_cons_of_mem k hx')
    have hdl_sum := length_le_sum_of_valid hdl_val
    have hsum_eq : rest.sum = rest.dropLast.sum + kLast := by
      conv_lhs => rw [hsplit]
      simp [hkLast_eq]
    omega
  dsimp only [isPruned] at hpr
  by_cases hgt : s + k0 + rem + max curMax k0 > smax
  · simp only [List.sum_cons] at hcap
    omega
  · simp only [hgt, ↓reduceIte, pow2Safe_eq, decide_eq_true_eq] at hpr
    let newMax := max curMax k0
    let u := matMulNat (matPowN1 rem) (matMulNkNat k0 q)
    let ks1 : List ℕ := revPre.reverse ++ (k0 :: (List.replicate rem 1 ++ [newMax]))
    let ks2 : List ℕ := revPre.reverse ++ (k :: rest)
    have hlen1 : ks1.length = revPre.length + rem + 2 := by
      simp [ks1]; omega
    have hlen2 : ks2.length = revPre.length + rem + 2 := by
      simp [ks2, hlen]; omega
    have hlen_eq : ks1.length = ks2.length := by omega
    have hks1_sum : ks1.sum = s + k0 + rem + newMax := by
      simp only [ks1, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
        smul_eq_mul, mul_one, List.sum_reverse, add_zero, hs]
      omega
    have hks1_tr : traceNat ks1 = u.c * 2 ^ newMax + u.b + 2 * u.d := by
      unfold traceNat
      have hre : ks1 = ((revPre.reverse ++ [k0]) ++ List.replicate rem 1) ++ [newMax] := by
        simp [ks1, List.append_assoc]
      rw [hre, matProdNat_concat, matProdNat_append, matProdNat_concat, ← hq,
        ← matPowN1_eq_matProdNat rem]
      simp only [matMulNkNat, u]
      omega
    have hle_coord : ∀ i (hi : i < ks1.length), ks1[i] ≤ ks2[i]'(hlen_eq ▸ hi) := by
      intro i hi
      have hpre_len : revPre.reverse.length = revPre.length := List.length_reverse
      by_cases h1 : i < revPre.length
      · simp only [ks1, ks2, List.getElem_append_left (hpre_len.symm ▸ h1), le_refl]
      · by_cases h2 : i = revPre.length
        · subst h2
          have hge : revPre.reverse.length ≤ revPre.length := by rw [hpre_len]
          dsimp only [ks1, ks2]
          rw [List.getElem_append_right hge, List.getElem_append_right hge]
          simp only [hpre_len, Nat.sub_self, List.getElem_cons_zero]
          exact hk0k
        · let j := i - (revPre.length + 1)
          have hj_lt : j < rem + 1 := by omega
          have hidx1 : ks1[i] = (List.replicate rem 1 ++ [newMax])[j]'(by simp [j]; omega) := by
            have hge : revPre.reverse.length ≤ i := by omega
            simp only [ks1, List.getElem_append_right hge]
            have hpos_sub : i - revPre.reverse.length = j + 1 := by omega
            simp only [hpos_sub, List.getElem_cons_succ]
          have hidx2 : ks2[i]'(hlen_eq ▸ hi) = rest[j]'(by omega) := by
            have hge : revPre.reverse.length ≤ i := by omega
            simp only [ks2, List.getElem_append_right hge]
            have hpos_sub : i - revPre.reverse.length = j + 1 := by omega
            simp only [hpos_sub, List.getElem_cons_succ]
          rw [hidx1, hidx2]
          by_cases hj : j < rem
          · simp only [List.getElem_append_left (by simp [hj] : j < (List.replicate rem 1).length),
              List.getElem_replicate]
            exact hval rest[j] (List.mem_cons_of_mem k (List.getElem_mem _))
          · have hj_eq : j = rem := by omega
            have hleft : (List.replicate rem 1 ++ [newMax])[j]'(by simp [j]; omega) = newMax := by
              have hge : (List.replicate rem 1).length ≤ j := by simp; omega
              rw [List.getElem_append_right hge]
              simp only [List.length_replicate, hj_eq, Nat.sub_self, List.getElem_cons_zero]
            have hright : rest[j]'(by omega) = kLast := by
              rw [hkLast_eq, List.getLast_eq_getElem hne_r]
              congr 1; omega
            rw [hleft, hright]
            exact hnewMax_le
    have hlb := unimodular_trace_lower_bound (by omega : 2 ≤ ks1.length) hlen_eq hle_coord huni
    rw [hks1_tr, hks1_sum] at hlb
    dsimp only [u, newMax] at hlb
    omega

/-- Soundness of binary-tree `dfsLive` over `[lo, lo + 2 ^ depth)`. -/
private theorem dfsLive_sound_of_step {rem smax : ℕ} {allowed : List (List ℕ)}
    {stepFn : List ℕ → Mat2Nat → ℕ → ℕ → Bool}
    (hstep : ∀ (revPre : List ℕ) (q : Mat2Nat) (s curMax : ℕ),
      q = matProdNat revPre.reverse → s = revPre.sum →
      stepFn revPre q s curMax = true →
      ∀ (suf : List ℕ), suf.length = rem + 1 → IsValidPattern suf →
        (∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne) →
        s + suf.sum ≤ smax → 2 ≤ revPre.length + (rem + 1) →
        IsUnimodular (revPre.reverse ++ suf) →
        (revPre.reverse ++ suf) ∈ allowed) :
    ∀ (depth : ℕ) (revPre : List ℕ) (q : Mat2Nat) (s curMax lo : ℕ),
      q = matProdNat revPre.reverse → s = revPre.sum →
      dfsLive stepFn depth rem revPre q (matPowN1 rem) s curMax smax lo = true →
      ∀ (k : ℕ) (rest : List ℕ), lo ≤ k → k < lo + 2 ^ depth → rest.length = rem + 1 →
        IsValidPattern (k :: rest) →
        (∀ hne : (k :: rest) ≠ [],
          curMax ≤ (k :: rest).getLast hne ∧ ∀ x ∈ (k :: rest), x ≤ (k :: rest).getLast hne) →
        s + (k :: rest).sum ≤ smax →
        IsUnimodular (revPre.reverse ++ (k :: rest)) →
        (revPre.reverse ++ (k :: rest)) ∈ allowed := by
  intro depth
  induction depth with
  | zero =>
    intro revPre q s curMax lo hq hs hchk k rest hlo hhi hlen hval hmax hcap huni
    have hkeq : k = lo := by simp at hhi; omega
    subst hkeq
    have hne : (k :: rest) ≠ [] := List.cons_ne_nil _ _
    have hne_r : rest ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨hcurMax_le, hall_le⟩ := hmax hne
    have hkLast_eq : (k :: rest).getLast hne = rest.getLast hne_r := List.getLast_cons hne_r
    have hnewMax_le : max curMax k ≤ rest.getLast hne_r :=
      max_le (hkLast_eq ▸ hcurMax_le) (hkLast_eq ▸ hall_le k List.mem_cons_self)
    have hq' : matMulNkNat k q = matProdNat (k :: revPre).reverse := by
      rw [List.reverse_cons, matProdNat_concat, ← hq]
    have hs' : s + k = (k :: revPre).sum := by simp [hs, add_comm]
    have hrec := hstep (k :: revPre) (matMulNkNat k q) (s + k) (max curMax k)
      hq' hs' hchk rest hlen
      (fun x hx => hval x (List.mem_cons_of_mem k hx))
      (fun _ => ⟨hnewMax_le, fun x hx => hkLast_eq ▸ hall_le x (List.mem_cons_of_mem k hx)⟩)
      (by simp only [List.sum_cons] at hcap; omega)
      (by simp; omega)
      (by simpa [List.reverse_cons, List.append_assoc] using huni)
    simpa [List.reverse_cons, List.append_assoc] using hrec
  | succ d ih =>
    intro revPre q s curMax lo hq hs hchk k rest hlo hhi hlen hval hmax hcap huni
    dsimp only [dfsLive] at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hkmid : k < lo + 2 ^ d
    · exact ih revPre q s curMax lo hq hs hchk.1 k rest hlo hkmid hlen hval hmax hcap huni
    · have hge : lo + 2 ^ d ≤ k := by omega
      have hhi' : k < (lo + 2 ^ d) + 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        omega
      by_cases hpr : isPruned rem q (matPowN1 rem) s curMax smax (lo + 2 ^ d) = true
      · exact False.elim (isPruned_sound hq hs hge hlen hval hmax hcap huni hpr)
      · have hpr' : isPruned rem q (matPowN1 rem) s curMax smax (lo + 2 ^ d) = false :=
          Bool.eq_false_iff.mpr hpr
        have hright : dfsLive stepFn d rem revPre q (matPowN1 rem) s curMax smax (lo + 2 ^ d) = true := by
          simpa [hpr'] using hchk.2
        exact ih revPre q s curMax (lo + 2 ^ d) hq hs hright k rest hge hhi' hlen hval hmax hcap huni

/-- Soundness of exponentially galloping `dfsGallop` for all `k ≥ lo`. -/
private theorem dfsGallop_sound_of_step {rem smax : ℕ} {allowed : List (List ℕ)}
    {stepFn : List ℕ → Mat2Nat → ℕ → ℕ → Bool}
    (hstep : ∀ (revPre : List ℕ) (q : Mat2Nat) (s curMax : ℕ),
      q = matProdNat revPre.reverse → s = revPre.sum →
      stepFn revPre q s curMax = true →
      ∀ (suf : List ℕ), suf.length = rem + 1 → IsValidPattern suf →
        (∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne) →
        s + suf.sum ≤ smax → 2 ≤ revPre.length + (rem + 1) →
        IsUnimodular (revPre.reverse ++ suf) →
        (revPre.reverse ++ suf) ∈ allowed) :
    ∀ (stages : ℕ) (revPre : List ℕ) (q : Mat2Nat) (s curMax lo d : ℕ),
      q = matProdNat revPre.reverse → s = revPre.sum →
      dfsGallop stepFn stages rem revPre q (matPowN1 rem) s curMax smax lo d = true →
      ∀ (k : ℕ) (rest : List ℕ), lo ≤ k → rest.length = rem + 1 →
        IsValidPattern (k :: rest) →
        (∀ hne : (k :: rest) ≠ [],
          curMax ≤ (k :: rest).getLast hne ∧ ∀ x ∈ (k :: rest), x ≤ (k :: rest).getLast hne) →
        s + (k :: rest).sum ≤ smax →
        IsUnimodular (revPre.reverse ++ (k :: rest)) →
        (revPre.reverse ++ (k :: rest)) ∈ allowed := by
  intro stages
  induction stages with
  | zero =>
    intro revPre q s curMax lo d _ _ hchk
    simp [dfsGallop] at hchk
  | succ stages' ih =>
    intro revPre q s curMax lo d hq hs hchk k rest hlo hlen hval hmax hcap huni
    dsimp only [dfsGallop] at hchk
    by_cases hpr : isPruned rem q (matPowN1 rem) s curMax smax lo = true
    · exact False.elim (isPruned_sound hq hs hlo hlen hval hmax hcap huni hpr)
    · have hpr' : isPruned rem q (matPowN1 rem) s curMax smax lo = false :=
        Bool.eq_false_iff.mpr hpr
      simp only [hpr', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases hlt : k < lo + 2 ^ d
      · exact dfsLive_sound_of_step hstep d revPre q s curMax lo hq hs hchk.1
          k rest hlo hlt hlen hval hmax hcap huni
      · exact ih revPre q s curMax (lo + 2 ^ d) (d + 1) hq hs hchk.2
          k rest (by omega) hlen hval hmax hcap huni

/-- Soundness of `dfsCheck` for any remaining depth `left ≥ 1`. -/
theorem dfsCheck_sound :
    ∀ (left : ℕ) (revPre : List ℕ) (q : Mat2Nat) (s curMax smax : ℕ)
      (allowed : List (List ℕ)),
      1 ≤ left →
      q = matProdNat revPre.reverse → s = revPre.sum →
      dfsCheck left revPre q s curMax smax allowed = true →
      ∀ (suf : List ℕ), suf.length = left → IsValidPattern suf →
        (∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne) →
        s + suf.sum ≤ smax → 2 ≤ revPre.length + left →
        IsUnimodular (revPre.reverse ++ suf) →
        (revPre.reverse ++ suf) ∈ allowed := by
  intro left
  induction left with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ left' ih =>
    cases left' with
    | zero =>
      intro revPre q s curMax smax allowed _ hq hs hchk suf hlen hval hmax hcap _ huni
      match suf with
      | [kLast] =>
        have hk1 : 1 ≤ kLast := hval kLast List.mem_cons_self
        have hcur : curMax ≤ kLast := (hmax (List.cons_ne_nil _ _)).1
        have hcap' : s + kLast ≤ smax := by simpa using hcap
        exact checkLastUnimodular_sound hq hs hk1 hcur hcap' huni hchk
      | [] => simp at hlen
      | _ :: _ :: _ => simp at hlen
    | succ rem =>
      intro revPre q s curMax smax allowed _ hq hs hchk suf hlen hval hmax hcap _ huni
      match suf with
      | [] => simp at hlen
      | k :: rest =>
        have hk1 : 1 ≤ k := hval k List.mem_cons_self
        have hstep := fun rp q' s' cm hq' hs' hc sf hl hv hm hcp h2 hu =>
          ih rp q' s' cm smax allowed (by omega) hq' hs' hc sf hl hv hm hcp h2 hu
        exact dfsGallop_sound_of_step hstep 9 revPre q s curMax 1 0
          hq hs hchk k rest hk1 (by simp at hlen; omega) hval hmax hcap huni

/-- Top-level reduction: if `dfsCheck L [] ⟨1,0,0,1⟩ 0 1 (L + lucas L - 1) allowed = true`
for `L ≥ 2`, then EVERY valid unimodular pattern of length `L` is a cyclic shift of some
pattern in `allowed`! -/
theorem unimodular_classification_of_dfs {L : ℕ} (hL : 2 ≤ L) {allowed : List (List ℕ)}
    (hchk : dfsCheck L [] ⟨1, 0, 0, 1⟩ 0 1 (L + lucas L - 1) allowed = true)
    {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) (huni : IsUnimodular ks) :
    ∃ a ∈ allowed, IsCyclicShift ks a := by
  have hne : ks ≠ [] := by intro h; simp [h] at hlen; omega
  obtain ⟨r, hr, pre, kLast, hrot, hmax⟩ := exists_rotate_last_max hne
  let ks' := ks.rotate r
  have hlen' : ks'.length = L := by rw [List.length_rotate, hlen]
  have hval' : IsValidPattern ks' := fun x hx => hval x ((List.rotate_perm ks r).subset hx)
  have huni' : IsUnimodular ks' := (isUnimodular_rotate ks r).mpr huni
  have hcap : ks'.sum ≤ L + lucas L - 1 := by
    have h := unimodular_sum_le (by omega : 2 ≤ ks'.length) huni'
    simpa [hlen'] using h
  have hmem := dfsCheck_sound L [] ⟨1, 0, 0, 1⟩ 0 1 (L + lucas L - 1) allowed
    (by omega) rfl rfl hchk ks' hlen' hval'
    (fun hne' => by
      have hlast : ks'.getLast hne' = kLast := by simp [ks', hrot]
      rw [hlast]
      refine ⟨hval' kLast (by rw [show ks' = pre ++ [kLast] from hrot]; simp), fun x hx => ?_⟩
      rw [show ks' = pre ++ [kLast] from hrot, List.mem_append, List.mem_singleton] at hx
      rcases hx with hpre | rfl
      · exact hmax x hpre
      · exact le_refl _)
    (by simpa using hcap) (by simpa using hL) (by simpa using huni')
  exact ⟨ks', by simpa using hmem, ⟨r, hr, rfl⟩⟩

/-! ### 3. Complete Unimodular Exclusion for Even `L ∈ {2, 4, 6, 8, 10}` -/

theorem no_unimodular_L2 {ks : List ℕ} (hlen : ks.length = 2) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  intro huni
  have hchk : dfsCheck 2 [] ⟨1, 0, 0, 1⟩ 0 1 (2 + lucas 2 - 1) [] = true := by decide
  obtain ⟨_, hmem, _⟩ := unimodular_classification_of_dfs (by omega) hchk hlen hval huni
  simp at hmem

theorem no_unimodular_L4 {ks : List ℕ} (hlen : ks.length = 4) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  intro huni
  have hchk : dfsCheck 4 [] ⟨1, 0, 0, 1⟩ 0 1 (4 + lucas 4 - 1) [] = true := by decide
  obtain ⟨_, hmem, _⟩ := unimodular_classification_of_dfs (by omega) hchk hlen hval huni
  simp at hmem

theorem no_unimodular_L6 {ks : List ℕ} (hlen : ks.length = 6) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  intro huni
  have hchk : dfsCheck 6 [] ⟨1, 0, 0, 1⟩ 0 1 (6 + lucas 6 - 1) [] = true := by decide
  obtain ⟨_, hmem, _⟩ := unimodular_classification_of_dfs (by omega) hchk hlen hval huni
  simp at hmem

theorem no_unimodular_L8 {ks : List ℕ} (hlen : ks.length = 8) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  intro huni
  have hchk : dfsCheck 8 [] ⟨1, 0, 0, 1⟩ 0 1 (8 + lucas 8 - 1) [] = true := by decide
  obtain ⟨_, hmem, _⟩ := unimodular_classification_of_dfs (by omega) hchk hlen hval huni
  simp at hmem

theorem no_unimodular_L10 {ks : List ℕ} (hlen : ks.length = 10) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  intro huni
  have hchk : dfsCheck 10 [] ⟨1, 0, 0, 1⟩ 0 1 (10 + lucas 10 - 1) [] = true := by decide
  obtain ⟨_, hmem, _⟩ := unimodular_classification_of_dfs (by omega) hchk hlen hval huni
  simp at hmem

/-- **Proposition 4 (Complete Exclusion for Even `L ≤ 10`):**
There are ZERO valid unimodular patterns (`IsValidPattern`, every exponent `k_j ≥ 1`, and hence
zero unimodular cycles of `T_{+1}`) at every even length `L ∈ {2, 4, 6, 8, 10}`. -/
theorem no_unimodular_even_le_10 {L : ℕ} (hev : Even L) (hL2 : 2 ≤ L) (hL10 : L ≤ 10)
    {ks : List ℕ} (hlen : ks.length = L) (hval : IsValidPattern ks) :
    ¬ IsUnimodular ks := by
  rcases hev with ⟨m, rfl⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact no_unimodular_L2 hlen hval
  · exact no_unimodular_L4 hlen hval
  · exact no_unimodular_L6 hlen hval
  · exact no_unimodular_L8 hlen hval
  · exact no_unimodular_L10 hlen hval

/-! ### 4. Complete Unimodular Classification at `L = 12` (Pure-Kernel Split DFS) -/

/-- The two `k_L`-maximal rotations of `k12` and `k12Rev` found by the `L = 12` DFS. -/
def allowedL12 : List (List ℕ) :=
  [[1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4],
   [1, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4]]

/-- Helper splitting `dfsCheck (rem + 2)` into `k = 1` and `k ≥ 2` without increasing kernel depth. -/
private theorem dfsCheck_split_one {rem : ℕ} {revPre : List ℕ} {q : Mat2Nat} {s curMax smax : ℕ}
    {allowed : List (List ℕ)}
    (hq : q = matProdNat revPre.reverse) (hs : s = revPre.sum)
    (h1 : ∀ (rest : List ℕ), rest.length = rem + 1 → IsValidPattern (1 :: rest) →
      (∀ hne : (1 :: rest) ≠ [],
        curMax ≤ (1 :: rest).getLast hne ∧ ∀ x ∈ (1 :: rest), x ≤ (1 :: rest).getLast hne) →
      s + (1 :: rest).sum ≤ smax → IsUnimodular (revPre.reverse ++ (1 :: rest)) →
      (revPre.reverse ++ (1 :: rest)) ∈ allowed)
    (hge2 : dfsLoopFrom rem revPre q (matPowN1 rem) s curMax smax allowed 2 = true)
    (suf : List ℕ) (hlen : suf.length = rem + 2) (hval : IsValidPattern suf)
    (hmax : ∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne)
    (hcap : s + suf.sum ≤ smax) (huni : IsUnimodular (revPre.reverse ++ suf)) :
    (revPre.reverse ++ suf) ∈ allowed := by
  match suf with
  | [] => simp at hlen
  | k :: rest =>
    have hk1 : 1 ≤ k := hval k List.mem_cons_self
    by_cases hkeq : k = 1
    · subst hkeq
      exact h1 rest (by simp at hlen; omega) hval hmax hcap huni
    · have hstep := fun rp q' s' cm hq' hs' hc sf hl hv hm hcp h2 hu =>
        dfsCheck_sound (rem + 1) rp q' s' cm smax allowed (by omega) hq' hs' hc sf hl hv hm hcp h2 hu
      exact dfsGallop_sound_of_step hstep 9 revPre q s curMax 2 0
        hq hs hge2 k rest (by omega) (by simp at hlen; omega) hval hmax hcap huni

-- Precomputed small pure-kernel subtrees partitioning the 66,241-node `L = 12` tree
-- into fast chunks (each ≤ ~13,000 nodes, max stack depth ≤ 46, proved by pure-kernel `decide`).
private theorem l12_k1_ge2 :
    dfsLoopFrom 10 [] ⟨1, 0, 0, 1⟩ (matPowN1 10) 0 1 333 allowedL12 2 = true := by decide

private theorem l12_1_k2_eq2 :
    dfsCheck 10 [2, 1] (matProdNat [1, 2]) 3 2 333 allowedL12 = true := by decide

private theorem l12_1_k2_ge3 :
    dfsLoopFrom 9 [1] (matProdNat [1]) (matPowN1 9) 1 1 333 allowedL12 3 = true := by decide

private theorem l12_1_1_k3_eq2 :
    dfsCheck 9 [2, 1, 1] (matProdNat [1, 1, 2]) 4 2 333 allowedL12 = true := by decide

private theorem l12_1_1_k3_ge3 :
    dfsLoopFrom 8 [1, 1] (matProdNat [1, 1]) (matPowN1 8) 2 1 333 allowedL12 3 = true := by decide

private theorem l12_1_1_1_k4_ge2 :
    dfsLoopFrom 7 [1, 1, 1] (matProdNat [1, 1, 1]) (matPowN1 7) 3 1 333 allowedL12 2 = true := by
  decide

private theorem l12_1_1_1_1_k5_eq1 :
    dfsCheck 7 [1, 1, 1, 1, 1] (matProdNat [1, 1, 1, 1, 1]) 5 1 333 allowedL12 = true := by decide

private theorem l12_1_1_1_1_k5_ge2 :
    dfsLoopFrom 6 [1, 1, 1, 1] (matProdNat [1, 1, 1, 1]) (matPowN1 6) 4 1 333 allowedL12 2 = true := by
  decide

/-- Helper to combine `k = 1`, `k = 2`, `k ≥ 3` cleanly for `dfsCheck_split_two`.
Takes `q2, s2, m2` explicitly so `h2` matches syntactically without unfolding `dfsCheck`. -/
private theorem dfsCheck_split_two {rem : ℕ} {revPre : List ℕ} {q q2 : Mat2Nat}
    {s curMax smax s2 m2 : ℕ} {allowed : List (List ℕ)}
    (hq : q = matProdNat revPre.reverse) (hs : s = revPre.sum)
    (hq2 : q2 = matProdNat (revPre.reverse ++ [2]))
    (hs2 : s2 = s + 2) (hm2 : m2 = max curMax 2)
    (h1 : ∀ (rest : List ℕ), rest.length = rem + 1 → IsValidPattern (1 :: rest) →
      (∀ hne : (1 :: rest) ≠ [],
        curMax ≤ (1 :: rest).getLast hne ∧ ∀ x ∈ (1 :: rest), x ≤ (1 :: rest).getLast hne) →
      s + (1 :: rest).sum ≤ smax → IsUnimodular (revPre.reverse ++ (1 :: rest)) →
      (revPre.reverse ++ (1 :: rest)) ∈ allowed)
    (h2 : dfsCheck (rem + 1) (2 :: revPre) q2 s2 m2 smax allowed = true)
    (hge3 : dfsLoopFrom rem revPre q (matPowN1 rem) s curMax smax allowed 3 = true)
    (suf : List ℕ) (hlen : suf.length = rem + 2) (hval : IsValidPattern suf)
    (hmax : ∀ hne : suf ≠ [], curMax ≤ suf.getLast hne ∧ ∀ x ∈ suf, x ≤ suf.getLast hne)
    (hcap : s + suf.sum ≤ smax) (huni : IsUnimodular (revPre.reverse ++ suf)) :
    (revPre.reverse ++ suf) ∈ allowed := by
  match suf with
  | [] => simp at hlen
  | k :: rest =>
    have hk1 : 1 ≤ k := hval k List.mem_cons_self
    by_cases hk_1 : k = 1
    · subst hk_1
      exact h1 rest (by simp at hlen; omega) hval hmax hcap huni
    · by_cases hk_2 : k = 2
      · subst hk_2
        have hne_r : rest ≠ [] := by intro h; simp [h] at hlen
        have hne : (2 :: rest) ≠ [] := List.cons_ne_nil _ _
        obtain ⟨hc, hall⟩ := hmax hne
        have hlast_eq : (2 :: rest).getLast hne = rest.getLast hne_r := List.getLast_cons hne_r
        have h2le : 2 ≤ rest.getLast hne_r := hlast_eq ▸ hall 2 List.mem_cons_self
        have hres := dfsCheck_sound (rem + 1) (2 :: revPre) q2
          s2 m2 smax allowed (by omega)
          (by rw [hq2, List.reverse_cons]) (by simp [hs2, hs, add_comm]) h2 rest
          (by simp at hlen; omega)
          (fun x hx => hval x (List.mem_cons_of_mem 2 hx))
          (fun _ => ⟨hm2 ▸ max_le (hlast_eq ▸ hc) h2le,
            fun x hx => hlast_eq ▸ hall x (List.mem_cons_of_mem 2 hx)⟩)
          (by simp only [List.sum_cons] at hcap; omega) (by simp; omega)
          (by simpa [List.reverse_cons, List.append_assoc] using huni)
        simpa [List.reverse_cons, List.append_assoc] using hres
      · have hstep := fun rp q' s' cm hq' hs' hc sf hl hv hm hcp h2 hu =>
          dfsCheck_sound (rem + 1) rp q' s' cm smax allowed (by omega) hq' hs' hc sf hl hv hm hcp h2 hu
        exact dfsGallop_sound_of_step hstep 9 revPre q s curMax 3 0
          hq hs hge3 k rest (by omega) (by simp at hlen; omega) hval hmax hcap huni

/-- **Proposition 4 (Complete Unimodular Classification at `L = 12`):**
Every valid unimodular pattern `ks` of length `12` (unconditionally, with no cap assumption)
is a cyclic shift of either `k12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]` or its reversal twin
`k12Rev = [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1]`. -/
theorem unimodular_L12_classification {ks : List ℕ} (hlen : ks.length = 12)
    (hval : IsValidPattern ks) (huni : IsUnimodular ks) :
    IsCyclicShift ks k12 ∨ IsCyclicShift ks k12Rev := by
  have hne : ks ≠ [] := by intro h; simp [h] at hlen
  obtain ⟨r, hr, pre, kLast, hrot, hmax⟩ := exists_rotate_last_max hne
  let ks' := ks.rotate r
  have hlen' : ks'.length = 12 := by rw [List.length_rotate, hlen]
  have hval' : IsValidPattern ks' := fun x hx => hval x ((List.rotate_perm ks r).subset hx)
  have huni' : IsUnimodular ks' := (isUnimodular_rotate ks r).mpr huni
  have hcap : 0 + ks'.sum ≤ 333 := by
    have h := unimodular_sum_le (by omega : 2 ≤ ks'.length) huni'
    have h333 : 12 + lucas 12 - 1 = 333 := by decide
    rw [hlen', h333] at h
    omega
  have hmax' : ∀ hne' : ks' ≠ [], 1 ≤ ks'.getLast hne' ∧ ∀ x ∈ ks', x ≤ ks'.getLast hne' := by
    intro hne'
    have hlast : ks'.getLast hne' = kLast := by simp [ks', hrot]
    rw [hlast]
    refine ⟨hval' kLast (by rw [show ks' = pre ++ [kLast] from hrot]; simp), fun x hx => ?_⟩
    rw [show ks' = pre ++ [kLast] from hrot, List.mem_append, List.mem_singleton] at hx
    rcases hx with hpre | rfl
    · exact hmax x hpre
    · exact le_refl _
  -- Descend through our 8 verified chunks
  have hmem : ks' ∈ allowedL12 := by
    have hroot : ([] : List ℕ).reverse ++ ks' ∈ allowedL12 := by
      refine dfsCheck_split_one (rem := 10) rfl rfl (fun r1 hl1 hv1 hm1 hc1 hu1 => ?_)
        l12_k1_ge2 ks' hlen' hval' hmax' hcap (by simpa using huni')
      have h1_res : ([1] : List ℕ).reverse ++ r1 ∈ allowedL12 := by
        refine dfsCheck_split_two (rem := 9) (revPre := [1]) rfl rfl rfl rfl (by decide)
          (fun r2 hl2 hv2 hm2 hc2 hu2 => ?_) l12_1_k2_eq2 l12_1_k2_ge3 r1 hl1
          (fun x hx => hv1 x (List.mem_cons_of_mem 1 hx))
          (fun hne1' => by
            have heq := List.getLast_cons hne1' (a := 1)
            obtain ⟨hA, hB⟩ := hm1 (List.cons_ne_nil 1 r1)
            exact ⟨heq ▸ hA, fun x hx => heq ▸ hB x (List.mem_cons_of_mem 1 hx)⟩)
          (by simp only [List.sum_cons, List.sum_nil] at hc1 ⊢; omega)
          (by simpa using hu1)
        have h2_res : ([1, 1] : List ℕ).reverse ++ r2 ∈ allowedL12 := by
          refine dfsCheck_split_two (rem := 8) (revPre := [1, 1]) rfl rfl rfl rfl (by decide)
            (fun r3 hl3 hv3 hm3 hc3 hu3 => ?_) l12_1_1_k3_eq2 l12_1_1_k3_ge3 r2 hl2
            (fun x hx => hv2 x (List.mem_cons_of_mem 1 hx))
            (fun hne2' => by
              have heq := List.getLast_cons hne2' (a := 1)
              obtain ⟨hA, hB⟩ := hm2 (List.cons_ne_nil 1 r2)
              exact ⟨heq ▸ hA, fun x hx => heq ▸ hB x (List.mem_cons_of_mem 1 hx)⟩)
            (by simp only [List.sum_cons, List.sum_nil] at hc2 ⊢; omega)
            (by simpa using hu2)
          have h3_res : ([1, 1, 1] : List ℕ).reverse ++ r3 ∈ allowedL12 := by
            refine dfsCheck_split_one (rem := 7) (revPre := [1, 1, 1]) rfl rfl
              (fun r4 hl4 hv4 hm4 hc4 hu4 => ?_) l12_1_1_1_k4_ge2 r3 hl3
              (fun x hx => hv3 x (List.mem_cons_of_mem 1 hx))
              (fun hne3' => by
                have heq := List.getLast_cons hne3' (a := 1)
                obtain ⟨hA, hB⟩ := hm3 (List.cons_ne_nil 1 r3)
                exact ⟨heq ▸ hA, fun x hx => heq ▸ hB x (List.mem_cons_of_mem 1 hx)⟩)
              (by simp only [List.sum_cons, List.sum_nil] at hc3 ⊢; omega)
              (by simpa using hu3)
            have h4_res : ([1, 1, 1, 1] : List ℕ).reverse ++ r4 ∈ allowedL12 := by
              refine dfsCheck_split_one (rem := 6) (revPre := [1, 1, 1, 1]) rfl rfl
                (fun r5 hl5 hv5 hm5 hc5 hu5 => ?_) l12_1_1_1_1_k5_ge2 r4 hl4
                (fun x hx => hv4 x (List.mem_cons_of_mem 1 hx))
                (fun hne4' => by
                  have heq := List.getLast_cons hne4' (a := 1)
                  obtain ⟨hA, hB⟩ := hm4 (List.cons_ne_nil 1 r4)
                  exact ⟨heq ▸ hA, fun x hx => heq ▸ hB x (List.mem_cons_of_mem 1 hx)⟩)
                (by simp only [List.sum_cons, List.sum_nil] at hc4 ⊢; omega)
                (by simpa using hu4)
              have h5_res := dfsCheck_sound 7 [1, 1, 1, 1, 1] (matProdNat [1, 1, 1, 1, 1]) 5 1 333
                allowedL12 (by omega) rfl rfl l12_1_1_1_1_k5_eq1 r5 hl5
                (fun x hx => hv5 x (List.mem_cons_of_mem 1 hx))
                (fun hne5' => by
                  have heq := List.getLast_cons hne5' (a := 1)
                  obtain ⟨hA, hB⟩ := hm5 (List.cons_ne_nil 1 r5)
                  exact ⟨heq ▸ hA, fun x hx => heq ▸ hB x (List.mem_cons_of_mem 1 hx)⟩)
                (by simp only [List.sum_cons, List.sum_nil] at hc5 ⊢; omega) (by simp)
                (by simpa using hu5)
              simpa using h5_res
            simpa using h4_res
          simpa using h3_res
        simpa using h2_res
      simpa using h1_res
    simpa using hroot
  -- Each of the 2 allowed patterns rotates directly to `k12` or `k12Rev`
  simp only [allowedL12, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hA | hB
  · left
    refine ⟨(r + 1) % 12, by rw [hlen]; exact Nat.mod_lt _ (by omega), ?_⟩
    have hrot_mod : ks.rotate ((r + 1) % 12) = ks.rotate (r + 1) := by
      rw [← hlen]; exact List.rotate_mod ks (r + 1)
    rw [hrot_mod, ← List.rotate_rotate]
    change ks'.rotate 1 = k12
    rw [hA]; decide
  · right
    refine ⟨(r + 1) % 12, by rw [hlen]; exact Nat.mod_lt _ (by omega), ?_⟩
    have hrot_mod : ks.rotate ((r + 1) % 12) = ks.rotate (r + 1) := by
      rw [← hlen]; exact List.rotate_mod ks (r + 1)
    rw [hrot_mod, ← List.rotate_rotate]
    change ks'.rotate 1 = k12Rev
    rw [hB]; decide

/-- **Proposition 4 (Exact 2-Orbit Unimodular Theorem at `L = 12`):**
Every cycle `p` of `T_{+1}` of length `12` with unimodular halving pattern lies on the
orbit of either `(768247, 3121313)` or its reversal twin `(1102001, 4297121)`. -/
theorem unimodular_cycles_L12_exact {p : ℕ × ℕ} (hcyc : IsCycle 12 p)
    (huni : IsUnimodular (halvingPatternOf true p 12)) :
    (∃ r < 12, step^[r] p = (768247, 3121313)) ∨
      (∃ r < 12, step^[r] p = (1102001, 4297121)) := by
  let ks := halvingPatternOf true p 12
  have hlen : ks.length = 12 := halvingPatternOf_length true p 12
  have hval : IsValidPattern ks := halvingPatternOf_valid true hcyc.2.1 12
  have hc12 : step^[12] p = p := hcyc.2.2
  have hrot_pat : ∀ r, halvingPatternOf true (step^[r] p) 12 = ks.rotate r := fun r => by
    refine List.ext_getElem (by simp [halvingPatternOf_length, hlen]) fun j hj1 hj2 => ?_
    have hj12 : j < 12 := by simpa [halvingPatternOf_length] using hj1
    rw [halvingPatternOf_getElem true (step^[r] p) 12 j hj12, List.getElem_rotate]
    have hmod_step : ∀ n, step^[n % 12] p = step^[n] p := fun n => by
      have hdiv := Nat.div_add_mod n 12
      have hper : ∀ q, step^[12 * q] p = p := fun q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hc12]
      conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, hper]
    have hidx : ks[(j + r) % ks.length]'(Nat.mod_lt _ (by omega)) =
        stepExpOf true (step^[(j + r) % 12] p) := by
      have h1 := halvingPatternOf_getElem true p 12 ((j + r) % 12) (Nat.mod_lt _ (by omega))
      change ks[(j + r) % 12]'(by rw [hlen]; exact Nat.mod_lt _ (by omega)) =
          stepExpOf true (step^[(j + r) % 12] p) at h1
      simpa [hlen] using h1
    rw [hidx, hmod_step (j + r), Function.iterate_add_apply]
    rfl
  have hshift_cyc : ∀ r, IsCycle 12 (step^[r] p) := fun r =>
    ⟨by omega, isOddPair_stepOf_iterate true hcyc.2.1 r, by
      change step^[12] (step^[r] p) = step^[r] p
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hc12]⟩
  rcases unimodular_L12_classification hlen hval huni with ⟨r, hr, hrot⟩ | ⟨r, hr, hrot⟩
  · left
    refine ⟨r, hlen ▸ hr, ?_⟩
    have hpat_eq : halvingPatternOf true (step^[r] p) 12 = halvingPatternOf true (768247, 3121313) 12 := by
      rw [hrot_pat r, hrot, smallest_12_cycle.2.1]
    have hDne : denomD (halvingPatternOf true (step^[r] p) 12) ≠ 0 := by
      rw [hrot_pat r, hrot, smallest_12_cycle.2.2.2.2.2.1]; decide
    exact cycle_unique_of_denomD_ne_zero true (hshift_cyc r) smallest_12_cycle.1.1 hpat_eq hDne
  · right
    refine ⟨r, hlen ▸ hr, ?_⟩
    have hpat_eq : halvingPatternOf true (step^[r] p) 12 = halvingPatternOf true (1102001, 4297121) 12 := by
      rw [hrot_pat r, hrot, reversal_twin_12_cycle.2.1]
    have hDne : denomD (halvingPatternOf true (step^[r] p) 12) ≠ 0 := by
      rw [hrot_pat r, hrot, reversal_twin_12_cycle.2.2.2.2.1]; decide
    exact cycle_unique_of_denomD_ne_zero true (hshift_cyc r) reversal_twin_12_cycle.1.1 hpat_eq hDne

end C04EvenLoops
