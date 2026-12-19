/-
Copyright (c) 2026 Jaehong Moon. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import ZeroSumFP.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Structural properties of games satisfying Assumptions 1–2

* `exists_value` — the value `v`: every `x ∈ S_n` has a column with `c_jᵀ x ≤ v`, and
  `x ∈ N_x ↔ x ∈ S_n ∧ ∀ j, v ≤ c_jᵀ x`.
* `GameFacts` — the consequences of Assumptions 1–2 used by the dynamics:
  a column `v 𝟙` exists (`prop:existence_of_one_vector`), and no convex combination of
  non-constant columns that are tight at an equilibrium is a multiple of `𝟙`
  (`lemma:no_constant`, proved here without the minimax theorem).
* `gameFacts_of_assumptions` — Assumptions 1–2 (with `n ≥ 1`) give `GameFacts`.

The only measure-theoretic input is `Convex.addHaar_frontier` (a convex set of positive
Lebesgue measure has nonempty interior), used in the chart `embed`.
-/

public section

open Finset Set Metric MeasureTheory

namespace ZeroSumFP

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}

lemma colPay_add (x x' : Fin n → ℝ) (j : Fin m) :
    colPay A (x + x') j = colPay A x j + colPay A x' j := by
  simp [colPay, add_mul, Finset.sum_add_distrib]

lemma colPay_smul (c : ℝ) (x : Fin n → ℝ) (j : Fin m) :
    colPay A (c • x) j = c * colPay A x j := by
  simp [colPay, Finset.mul_sum, mul_assoc]

lemma colPay_single (i0 : Fin n) (j : Fin m) : colPay A (Pi.single i0 1) j = A i0 j := by
  simp [colPay, Pi.single_apply]

lemma rowPay_add (y y' : Fin m → ℝ) (i : Fin n) :
    rowPay A (y + y') i = rowPay A y i + rowPay A y' i := by
  simp [rowPay, mul_add, Finset.sum_add_distrib]

lemma rowPay_smul (c : ℝ) (y : Fin m → ℝ) (i : Fin n) :
    rowPay A (c • y) i = c * rowPay A y i := by
  simp [rowPay, Finset.mul_sum, mul_left_comm]

lemma rowPay_single (j0 : Fin m) (i : Fin n) : rowPay A (Pi.single j0 1) i = A i j0 := by
  simp [rowPay, Pi.single_apply]

/-- A constant column `c 𝟙` pays `c` against every mixed strategy. -/
lemma colPay_const {x : Fin n → ℝ} (hx : x ∈ simplex n) {j : Fin m} {c : ℝ}
    (hj : ∀ i, A i j = c) : colPay A x j = c := by
  simp only [colPay, hj, ← Finset.sum_mul, hx.2, one_mul]

/-- The value of the game, characterised through `N_x`. -/
theorem exists_value (h : (NEx A).Nonempty) :
    ∃ v : ℝ, (∀ x ∈ simplex n, ∃ j, colPay A x j ≤ v) ∧
      ∀ x, x ∈ NEx A ↔ x ∈ simplex n ∧ ∀ j, v ≤ colPay A x j := by
  obtain ⟨xb, hxbS, hxb⟩ := h
  obtain ⟨j1, -⟩ := hxb xb hxbS
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j1, mem_univ _⟩
  obtain ⟨jm, -, hjm⟩ := Finset.exists_mem_eq_inf' hne (colPay A xb)
  have V1 : ∀ x ∈ simplex n, ∃ j, colPay A x j ≤ Finset.univ.inf' hne (colPay A xb) := by
    intro x hx
    obtain ⟨j', hj'⟩ := hxb x hx
    exact ⟨j', by rw [hjm]; exact hj' jm⟩
  refine ⟨_, V1, fun x => ⟨fun hx => ⟨hx.1, fun j => ?_⟩, fun hx => ⟨hx.1, fun x' hx' => ?_⟩⟩⟩
  · obtain ⟨j', hj'⟩ := hx.2 xb hxbS
    exact (Finset.inf'_le _ (mem_univ j')).trans (hj' j)
  · obtain ⟨j', hj'⟩ := V1 x' hx'
    exact ⟨j', fun j => hj'.trans (hx.2 j)⟩

/-- Consequences of Assumptions 1–2 used in the dynamical part, for a value `v`. -/
structure GameFacts (A : Matrix (Fin n) (Fin m) ℝ) (v : ℝ) : Prop where
  V1 : ∀ x ∈ simplex n, ∃ j, colPay A x j ≤ v
  V2 : ∀ x, x ∈ NEx A ↔ x ∈ simplex n ∧ ∀ j, v ≤ colPay A x j
  /-- Assumption 2. -/
  mixed : ∀ x ∈ NEx A, ∀ i, 0 < x i
  /-- `prop:existence_of_one_vector`. -/
  const_col : ∃ j0, ∀ i, A i j0 = v
  /-- `lemma:no_constant`, for weights supported on tight non-constant columns. -/
  no_const : ∀ xs ∈ NEx A, ∀ θ : Fin m → ℝ, (∀ j, 0 ≤ θ j) → ∑ j, θ j = 1 →
    (∀ j, θ j ≠ 0 → colPay A xs j = v ∧ ¬ ∀ i, A i j = v) →
    ¬ ∃ c, ∀ i, ∑ j, θ j * A i j = c

/-! ### The chart -/

section Chart

variable {n' : ℕ}

lemma colPay_embed (A : Matrix (Fin (n' + 1)) (Fin m) ℝ) (z : Fin n' → ℝ) (j : Fin m) :
    colPay A (embed (n' + 1) z) j =
      A (Fin.last n') j + ∑ k, z k * (A k.castSucc j - A (Fin.last n') j) := by
  unfold colPay
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ k : Fin n', embed (n' + 1) z k.castSucc = z k := by
    intro k
    simp [embed, k.isLt]
  have h2 : embed (n' + 1) z (Fin.last n') = 1 - ∑ k, z k := by
    simp [embed]
  simp only [h1, h2, mul_sub, Finset.sum_sub_distrib, sub_mul, one_mul, Finset.sum_mul]
  ring

lemma embed_affine (z z' : Fin n' → ℝ) (a b : ℝ) (hab : a + b = 1) :
    embed (n' + 1) (a • z + b • z') = a • embed (n' + 1) z + b • embed (n' + 1) z' := by
  funext i
  simp only [embed, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination -hab

lemma norm_smul_single_le (k : Fin n') (t : ℝ) : ‖t • (Pi.single k 1 : Fin n' → ℝ)‖ ≤ |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  have : ‖(Pi.single k 1 : Fin n' → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  nlinarith [abs_nonneg t]

/-- A convex set of positive Lebesgue measure has nonempty interior. -/
lemma interior_nonempty_of_volume_pos {k : ℕ} {s : Set (Fin k → ℝ)} (hs : Convex ℝ s)
    (h : 0 < volume s) : (interior s).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : s ⊆ frontier s := by
    intro z hz
    rw [frontier, hne, Set.sdiff_empty]
    exact subset_closure hz
  have := (measure_mono hsub).trans_eq (hs.addHaar_frontier volume)
  exact lt_irrefl _ (h.trans_le this)

/-- Column constancy from local optimality in the chart. -/
lemma col_const_of_ball (A : Matrix (Fin (n' + 1)) (Fin m) ℝ) {v ε : ℝ} (hε : 0 < ε)
    {z0 : Fin n' → ℝ} (j : Fin m)
    (hge : ∀ k : Fin n', ∀ t : ℝ, |t| < ε →
      v ≤ colPay A (embed (n' + 1) (z0 + t • Pi.single k 1)) j)
    (heq : colPay A (embed (n' + 1) z0) j = v) : ∀ i, A i j = v := by
  have hpert : ∀ k : Fin n', ∀ t : ℝ,
      colPay A (embed (n' + 1) (z0 + t • Pi.single k 1)) j =
        colPay A (embed (n' + 1) z0) j + t * (A k.castSucc j - A (Fin.last n') j) := by
    intro k t
    rw [colPay_embed, colPay_embed]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, mul_assoc]
    ring
  have hk : ∀ k : Fin n', A k.castSucc j = A (Fin.last n') j := by
    intro k
    have h1 := hge k (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := hge k (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    rw [hpert, heq] at h1 h2
    have : 0 ≤ (ε / 2) * (A k.castSucc j - A (Fin.last n') j) := by linarith
    have : 0 ≤ -(ε / 2) * (A k.castSucc j - A (Fin.last n') j) := by linarith
    have hε2 : 0 < ε / 2 := by positivity
    nlinarith
  have hlast : A (Fin.last n') j = v := by
    rw [colPay_embed] at heq
    simpa [hk] using heq
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast k => rw [hk k, hlast]

end Chart

/-- Assumptions 1–2 (for `n ≥ 1`) imply `GameFacts`. -/
theorem gameFacts_of_assumptions {n' : ℕ} (A : Matrix (Fin (n' + 1)) (Fin m) ℝ)
    (hA1 : 0 < muS (n' + 1) (NEx A)) (hA2 : ∀ x ∈ NEx A, ∀ i, 0 < x i) :
    ∃ v, GameFacts A v := by
  have hne : (NEx A).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [muS, h] at hA1
  obtain ⟨v, V1, V2⟩ := exists_value hne
  -- convexity of the chart preimage (as a subset of `Fin n' → ℝ`)
  set P : Set (Fin n' → ℝ) := {z | embed (n' + 1) z ∈ NEx A} with hP
  have hA1' : 0 < volume P := hA1
  have hconv : Convex ℝ P := by
    intro z hz z' hz' a b ha hb hab
    simp only [hP, Set.mem_setOf_eq] at hz hz' ⊢
    rw [embed_affine z z' a b hab]
    rw [V2] at hz hz'
    rw [V2]
    refine ⟨⟨fun i => ?_, ?_⟩, fun j => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hz.1.1 i)) (mul_nonneg hb (hz'.1.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz.1.2, hz'.1.2]
      linarith
    · rw [colPay_add, colPay_smul, colPay_smul]
      have h1 := mul_nonneg ha (sub_nonneg.2 (hz.2 j))
      have h2 := mul_nonneg hb (sub_nonneg.2 (hz'.2 j))
      have h3 : a * v + b * v = v := by rw [← add_mul, hab, one_mul]
      nlinarith
  obtain ⟨z0, hz0⟩ := interior_nonempty_of_volume_pos hconv hA1'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz0)
  have hin : ∀ k : Fin n', ∀ t : ℝ, |t| < ε →
      embed (n' + 1) (z0 + t • Pi.single k 1) ∈ NEx A := by
    intro k t ht
    have : z0 + t • Pi.single k 1 ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact (norm_smul_single_le k t).trans_lt ht
    exact this
  have hx0 : embed (n' + 1) z0 ∈ NEx A := hball (Metric.mem_ball_self hε)
  have hge : ∀ j, ∀ k : Fin n', ∀ t : ℝ, |t| < ε →
      v ≤ colPay A (embed (n' + 1) (z0 + t • Pi.single k 1)) j :=
    fun j k t ht => ((V2 _).1 (hin k t ht)).2 j
  refine ⟨v, ⟨V1, V2, hA2, ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := V1 _ ((V2 _).1 hx0).1
    exact ⟨j, col_const_of_ball A hε j (hge j) (le_antisymm hj (((V2 _).1 hx0).2 j))⟩
  · intro xs hxs θ hθ0 hθ1 hθI ⟨c, hc⟩
    -- the θ-mixture pays `c` against every mixed strategy
    have hmix : ∀ x ∈ simplex (n' + 1), ∑ j, θ j * colPay A x j = c := by
      intro x hx
      calc ∑ j, θ j * colPay A x j = ∑ j, ∑ i, x i * (θ j * A i j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [colPay, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = ∑ i, ∑ j, x i * (θ j * A i j) := Finset.sum_comm
        _ = ∑ i, x i * ∑ j, θ j * A i j := by simp only [Finset.mul_sum]
        _ = c := by simp only [hc, ← Finset.sum_mul, hx.2, one_mul]
    have hcv : c = v := by
      rw [← hmix xs ((V2 xs).1 hxs).1]
      calc ∑ j, θ j * colPay A xs j = ∑ j, θ j * v := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases h : θ j = 0
            · simp [h]
            · rw [(hθI j h).1]
        _ = v := by rw [← Finset.sum_mul, hθ1, one_mul]
    obtain ⟨j1, hj1⟩ : ∃ j, θ j ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hθ1
    -- at any equilibrium, column `j1` pays at most `v`
    have hle : ∀ x ∈ NEx A, colPay A x j1 ≤ v := by
      intro x hx
      have hxv := (V2 x).1 hx
      have hsum : ∑ j, θ j * (colPay A x j - v) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hmix x hxv.1, ← Finset.sum_mul, hθ1,
          one_mul, hcv, sub_self]
      have hsingle := Finset.single_le_sum (f := fun j => θ j * (colPay A x j - v))
        (fun j _ => mul_nonneg (hθ0 j) (sub_nonneg.2 (hxv.2 j))) (mem_univ j1)
      simp only [hsum] at hsingle
      have hpos : 0 < θ j1 := lt_of_le_of_ne (hθ0 j1) (Ne.symm hj1)
      by_contra hcon
      push Not at hcon
      have : 0 < θ j1 * (colPay A x j1 - v) := mul_pos hpos (by linarith)
      linarith
    exact (hθI j1 hj1).2 (col_const_of_ball A hε j1 (hge j1)
      (le_antisymm (hle _ hx0) (((V2 _).1 hx0).2 j1)))

end ZeroSumFP
