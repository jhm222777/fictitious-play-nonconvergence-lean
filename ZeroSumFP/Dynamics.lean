/-
Copyright (c) 2026 Jaehong Moon. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import ZeroSumFP.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# FP dynamics: cumulative form, inertia, and the interior/boundary arguments

Cumulative vectors `X k = (k + k₁) x̂(k)`, `Y k = (k + k₂) ŷ(k)` evolve by adding the played
pure strategy (`X_succ`, `Y_succ`). For a game with `GameFacts A v`:

* `GameFacts.no_tied` — `prop:interior_instability`: if `x̂(0) ∉ N_x` and `n ≥ 2`, the region
  `N_x × ⋂_i Y_i` is never visited at times `k ≥ 1`. **This is the only place `n ≥ 2` is used**
  (a pure strategy is not fully mixed).
* `quota` — `lemma:quota`.
* `GameFacts.infinitely_many_dev` — Player 2 leaves the constant columns infinitely often.
* `GameFacts.not_tendsto` — the counting argument of `prop:boundary_instability`, which here
  covers interior and boundary limits at once.
-/

public section

open Finset Set Filter Topology Metric

namespace ZeroSumFP

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}

namespace FPRun

variable (R : FPRun A)

/-- Cumulative play of Player 1, `(k + k₁) x̂(k)`. -/
noncomputable def X (k : ℕ) : Fin n → ℝ := ((k : ℝ) + R.k1) • R.xhat k

/-- Cumulative play of Player 2, `(k + k₂) ŷ(k)`. -/
noncomputable def Y (k : ℕ) : Fin m → ℝ := ((k : ℝ) + R.k2) • R.yhat k

lemma X_succ (k : ℕ) : R.X (k + 1) = R.X k + Pi.single (R.p k) 1 := by
  have hpos : (0 : ℝ) < k + R.k1 + 1 := by have := R.k1_nonneg; positivity
  simp only [X, R.xhat_succ k, smul_smul, Nat.cast_succ]
  rw [show ((k : ℝ) + 1 + R.k1) * ((k : ℝ) + R.k1 + 1)⁻¹ = 1 by
    rw [show (k : ℝ) + 1 + R.k1 = k + R.k1 + 1 by ring]; exact mul_inv_cancel₀ hpos.ne']
  rw [one_smul]

lemma Y_succ (k : ℕ) : R.Y (k + 1) = R.Y k + Pi.single (R.q k) 1 := by
  have hpos : (0 : ℝ) < k + R.k2 + 1 := by have := R.k2_nonneg; positivity
  simp only [Y, R.yhat_succ k, smul_smul, Nat.cast_succ]
  rw [show ((k : ℝ) + 1 + R.k2) * ((k : ℝ) + R.k2 + 1)⁻¹ = 1 by
    rw [show (k : ℝ) + 1 + R.k2 = k + R.k2 + 1 by ring]; exact mul_inv_cancel₀ hpos.ne']
  rw [one_smul]

lemma X_nonneg_sum (k : ℕ) : (∀ i, 0 ≤ R.X k i) ∧ ∑ i, R.X k i = k + R.k1 := by
  induction k with
  | zero =>
    rcases R.k1_nonneg.eq_or_lt with h | h
    · simp [X, R.x0_zero h.symm, ← h]
    · have hS := R.x0_pos h
      refine ⟨fun i => ?_, ?_⟩
      · simp only [X, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (by simp [R.k1_nonneg]) (hS.1 i)
      · simp only [X, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hS.2]
        simp
  | succ k ih =>
    rw [R.X_succ]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      have := ih.1 i
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib, ih.2]
      ring

lemma xhat_eq (k : ℕ) (h : 0 < (k : ℝ) + R.k1) : R.xhat k = ((k : ℝ) + R.k1)⁻¹ • R.X k := by
  simp [X, smul_smul, inv_mul_cancel₀ h.ne']

lemma xhat_mem (k : ℕ) (h : 0 < (k : ℝ) + R.k1) : R.xhat k ∈ simplex n := by
  rw [R.xhat_eq k h]
  obtain ⟨h1, h2⟩ := R.X_nonneg_sum k
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 h.le) (h1 i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h2]
    exact inv_mul_cancel₀ h.ne'

lemma xhat_mem_of_one_le {k : ℕ} (hk : 1 ≤ k) : R.xhat k ∈ simplex n := by
  refine R.xhat_mem k ?_
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := R.k1_nonneg
  linarith

lemma colPay_X (k : ℕ) (j : Fin m) :
    colPay A (R.X k) j = ((k : ℝ) + R.k1) * colPay A (R.xhat k) j := colPay_smul _ _ _

lemma p_br_Y (k : ℕ) (i : Fin n) : rowPay A (R.Y k) i ≤ rowPay A (R.Y k) (R.p k) := by
  simp only [Y, rowPay_smul]
  exact mul_le_mul_of_nonneg_left (R.p_br k i) (by have := R.k2_nonneg; positivity)

/-- If action `j` is not played during `[T, T + L)`, its cumulative count does not change. -/
lemma X_const (j : Fin n) (T : ℕ) :
    ∀ L, (∀ τ, T ≤ τ → τ < T + L → R.p τ ≠ j) → R.X (T + L) j = R.X T j := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro h
    rw [← add_assoc, R.X_succ, Pi.add_apply, ih (fun τ h1 h2 => h τ h1 (by omega)),
      Pi.single_eq_of_ne (Ne.symm (h (T + L) (by omega) (by omega))), add_zero]

/-- `ŷ(k) ∈ ⋂_i Y_i`: all of Player 1's actions are best responses. -/
def Tied (k : ℕ) : Prop := ∀ i i', rowPay A (R.Y k) i = rowPay A (R.Y k) i'

/-- `lemma:quota`: if `x̂ → x*` with `x*_j > 0`, then for every `M ≥ 1`, action `j` is played
in every window `[T, T + ⌊T/M⌋)` with `T` large. -/
theorem quota {xs : Fin n → ℝ} (hconv : Tendsto R.xhat atTop (𝓝 xs)) (j : Fin n)
    (hj : 0 < xs j) (M : ℕ) (hM : 1 ≤ M) :
    ∀ᶠ T in atTop, ∃ τ, T ≤ τ ∧ τ < T + T / M ∧ R.p τ = j := by
  set a := xs j with ha
  have hcj : Tendsto (fun t => R.xhat t j) atTop (𝓝 a) :=
    ((continuous_apply j).tendsto xs).comp hconv
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set ε := a / (12 * (M : ℝ)) with hεdef
  have hε : 0 < ε := by positivity
  have hε' : ε * (12 * M) = a := by rw [hεdef]; field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcj ε hε
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, 2 * (M : ℝ) + R.k1 + 1 ≤ N2 := exists_nat_ge _
  filter_upwards [eventually_ge_atTop (max N N2)] with T hT
  by_contra hcon
  push Not at hcon
  have hX := R.X_const j T (T / M) (fun τ h1 h2 => hcon τ h1 h2)
  have hT1 := hN T (le_of_max_le_left hT)
  have hT2 := hN (T + T / M) ((le_of_max_le_left hT).trans (Nat.le_add_right _ _))
  rw [Real.dist_eq, abs_lt] at hT1 hT2
  simp only [X, Pi.smul_apply, smul_eq_mul] at hX
  set w : ℕ := T / M with hw
  have hw1 : (M : ℝ) * w + ((T % M : ℕ) : ℝ) = T := by exact_mod_cast Nat.div_add_mod T M
  have hw2 : ((T % M : ℕ) : ℝ) < M := by exact_mod_cast Nat.mod_lt T (by omega)
  have hw3 : (w : ℝ) ≤ T := by exact_mod_cast Nat.div_le_self T M
  have hTN2 : (N2 : ℝ) ≤ T := by exact_mod_cast le_of_max_le_right hT
  push_cast at hX
  have hk1 := R.k1_nonneg
  have hTpos : (0 : ℝ) ≤ T := by positivity
  have hwpos : (0 : ℝ) ≤ w := by positivity
  have e1 : ((T : ℝ) + w + R.k1) * (a - ε) ≤ ((T : ℝ) + w + R.k1) * R.xhat (T + w) j :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : ((T : ℝ) + R.k1) * R.xhat T j ≤ ((T : ℝ) + R.k1) * (a + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have s1 : (w : ℝ) * a ≤ ε * (2 * T + w + 2 * R.k1) := by nlinarith
  have s2 : 12 * (M : ℝ) * (w * a) ≤ a * (2 * T + w + 2 * R.k1) := by
    have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 12 * M)
    calc 12 * (M : ℝ) * (w * a) ≤ 12 * M * (ε * (2 * T + w + 2 * R.k1)) := this
      _ = (ε * (12 * M)) * (2 * T + w + 2 * R.k1) := by ring
      _ = a * (2 * T + w + 2 * R.k1) := by rw [hε']
  have s3 : (M : ℝ) * w > T - M := by linarith
  have s4 := mul_lt_mul_of_pos_left s3 (by positivity : (0 : ℝ) < 12 * a)
  have s5 : a * (2 * T + w + 2 * R.k1) ≤ a * (3 * T + 2 * R.k1) :=
    mul_le_mul_of_nonneg_left (by linarith) hj.le
  have s6 : a * (12 * ((T : ℝ) - M)) < a * (3 * T + 2 * R.k1) := by nlinarith
  have s7 := lt_of_mul_lt_mul_left s6 hj.le
  linarith

end FPRun

namespace GameFacts

variable {v : ℝ} (hG : GameFacts A v)
include hG

/-- A non-constant column that is a best response to some `x ∈ S_n` has an entry `< v`
(`lemma:one_component_less_v`, for the columns that FP can actually play; no appeal to
Assumption 0 / Pearce's lemma is needed). -/
lemma br_col_lt {x : Fin n → ℝ} (hx : x ∈ simplex n) {j : Fin m}
    (hbr : ∀ l, colPay A x j ≤ colPay A x l) (hj : ¬ ∀ i, A i j = v) : ∃ i, A i j < v := by
  by_contra h
  push Not at h
  obtain ⟨j0, hj0⟩ := hG.const_col
  have hle : colPay A x j ≤ v := (hbr j0).trans_eq (colPay_const hx hj0)
  have hge' : ∀ i, 0 ≤ x i * (A i j - v) := fun i => mul_nonneg (hx.1 i) (sub_nonneg.2 (h i))
  have hsum : ∑ i, x i * (A i j - v) = colPay A x j - v := by
    simp only [colPay, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.2, one_mul]
  have hnn : 0 ≤ ∑ i, x i * (A i j - v) := Finset.sum_nonneg fun i _ => hge' i
  have h0 : ∑ i, x i * (A i j - v) = 0 := le_antisymm (by linarith) hnn
  have hzero : ∀ i, x i * (A i j - v) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hge' i)).1 h0 i (mem_univ i)
  push Not at hj
  obtain ⟨i1, hi1⟩ := hj
  have hgt : v < A i1 j := lt_of_le_of_ne (h i1) (Ne.symm hi1)
  have hx1 : x i1 = 0 := by
    rcases mul_eq_zero.1 (hzero i1) with h' | h'
    · exact h'
    · exact absurd h' (by linarith)
  have hnot : x ∉ NEx A := fun hN => by have := hG.mixed x hN i1; linarith
  rw [hG.V2] at hnot
  push Not at hnot
  obtain ⟨l, hl⟩ := hnot hx
  have := hbr l
  linarith

/-- A best response that is a constant column `v 𝟙` certifies an equilibrium (`X₁ = N_x`). -/
lemma mem_of_const_br {x : Fin n → ℝ} (hx : x ∈ simplex n) {j : Fin m}
    (hj : ∀ i, A i j = v) (hbr : ∀ l, colPay A x j ≤ colPay A x l) : x ∈ NEx A :=
  (hG.V2 x).2 ⟨hx, fun l => (colPay_const hx hj).symm.le.trans (hbr l)⟩

/-- One backward step of `prop:interior_instability`. -/
lemma step (R : FPRun A) (k : ℕ) (hk : R.xhat k ∈ simplex n) (hN : R.xhat (k + 1) ∈ NEx A)
    (hT : R.Tied (k + 1)) : R.xhat k ∈ NEx A ∧ R.Tied k := by
  have hY : ∀ i, rowPay A (R.Y (k + 1)) i = rowPay A (R.Y k) i + A i (R.q k) := by
    intro i; rw [R.Y_succ, rowPay_add, rowPay_single]
  by_cases hJ : ∀ i, A i (R.q k) = v
  · refine ⟨hG.mem_of_const_br hk hJ (R.q_br k), fun i i' => ?_⟩
    have := hT i i'
    rw [hY, hY, hJ, hJ] at this
    linarith
  · exfalso
    obtain ⟨l0, hl0⟩ := hG.br_col_lt hk (R.q_br k) hJ
    have hmin : ∀ l, A (R.p k) (R.q k) ≤ A l (R.q k) := by
      intro l
      have h1 := hT l (R.p k)
      rw [hY, hY] at h1
      have h2 := R.p_br_Y k l
      linarith
    obtain ⟨j0, hj0⟩ := hG.const_col
    have hqv : colPay A (R.xhat k) (R.q k) ≤ v := (R.q_br k j0).trans_eq (colPay_const hk hj0)
    have hk1 : (0 : ℝ) ≤ k + R.k1 := by have := R.k1_nonneg; positivity
    have hX : colPay A (R.X (k + 1)) (R.q k) = colPay A (R.X k) (R.q k) + A (R.p k) (R.q k) := by
      rw [R.X_succ, colPay_add, colPay_single]
    rw [R.colPay_X, R.colPay_X] at hX
    have hge := ((hG.V2 _).1 hN).2 (R.q k)
    push_cast at hX
    have h1 : ((k : ℝ) + R.k1) * colPay A (R.xhat k) (R.q k) ≤ ((k : ℝ) + R.k1) * v :=
      mul_le_mul_of_nonneg_left hqv hk1
    have h2 : ((k : ℝ) + 1 + R.k1) * v ≤ ((k : ℝ) + 1 + R.k1) * colPay A (R.xhat (k + 1)) (R.q k) :=
      mul_le_mul_of_nonneg_left hge (by linarith)
    have := hmin l0
    nlinarith

/-- `prop:interior_instability`: started outside `N_x`, FP never visits `N_x × ⋂_i Y_i` at
times `k ≥ 1`. Needs `n ≥ 2` exactly once: `x̂(1)` is a pure strategy when `k₁ = 0`. -/
theorem no_tied (R : FPRun A) (hn : 2 ≤ n) (hx0 : R.xhat 0 ∉ NEx A) :
    ∀ k, R.xhat (k + 1) ∈ NEx A → ¬ R.Tied (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro hN hT
    rcases R.k1_nonneg.eq_or_lt with h | h
    · have hx1 : R.xhat 1 = Pi.single (R.p 0) 1 := by
        have e := R.xhat_succ 0
        rw [R.x0_zero h.symm, ← h] at e
        simpa using e
      obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ R.p 0 := by
        by_cases hp : (R.p 0 : ℕ) = 0
        · refine ⟨⟨1, by omega⟩, fun h' => ?_⟩
          have := congrArg Fin.val h'
          simp only at this
          omega
        · refine ⟨⟨0, by omega⟩, fun h' => hp ?_⟩
          rw [← h']
      have := hG.mixed _ hN i
      rw [hx1, Pi.single_eq_of_ne hi] at this
      exact lt_irrefl _ this
    · exact hx0 (hG.step R 0 (R.x0_pos h) hN hT).1
  | succ k ih =>
    intro hN hT
    obtain ⟨h1, h2⟩ := hG.step R (k + 1) (R.xhat_mem_of_one_le (by omega)) hN hT
    exact ih h1 h2

/-- Player 2 leaves the constant columns infinitely often. -/
theorem infinitely_many_dev (R : FPRun A) (hn : 2 ≤ n) (hx0 : R.xhat 0 ∉ NEx A)
    {xs : Fin n → ℝ} (hxs : xs ∈ NEx A) (hconv : Tendsto R.xhat atTop (𝓝 xs)) :
    ∀ K, ∃ t, K ≤ t ∧ ¬ ∀ i, A i (R.q t) = v := by
  intro K
  by_contra hcon
  push Not at hcon
  have hKN : R.xhat (K + 1) ∈ NEx A :=
    hG.mem_of_const_br (R.xhat_mem_of_one_le (by omega)) (hcon (K + 1) (by omega))
      (R.q_br (K + 1))
  have hnt := hG.no_tied R hn hx0 K hKN
  obtain ⟨ilo, ihi, hlt⟩ :
      ∃ ilo ihi, rowPay A (R.Y (K + 1)) ilo < rowPay A (R.Y (K + 1)) ihi := by
    by_contra h
    push Not at h
    exact hnt fun i i' => le_antisymm (h i' i) (h i i')
  have hinv : ∀ t, K + 1 ≤ t → rowPay A (R.Y t) ihi - rowPay A (R.Y t) ilo =
      rowPay A (R.Y (K + 1)) ihi - rowPay A (R.Y (K + 1)) ilo := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [R.Y_succ, rowPay_add, rowPay_add, rowPay_single, rowPay_single,
        hcon t (by omega) ihi, hcon t (by omega) ilo]
      linarith
  have hnever : ∀ t, K + 1 ≤ t → R.p t ≠ ilo := by
    intro t ht hp
    have h1 := R.p_br_Y t ihi
    rw [hp] at h1
    have := hinv t ht
    linarith
  obtain ⟨T, hT⟩ := ((R.quota hconv ilo (hG.mixed xs hxs ilo) 1 le_rfl).and
    (eventually_ge_atTop (K + 1))).exists
  obtain ⟨τ, h1, -, h3⟩ := hT.1
  exact hnever τ (le_trans hT.2 h1) h3

/-- Near the limit, Player 2 only plays columns that are tight at the limit. -/
theorem eventually_tight (R : FPRun A) {xs : Fin n → ℝ} (hxs : xs ∈ NEx A)
    (hconv : Tendsto R.xhat atTop (𝓝 xs)) :
    ∃ K0, 1 ≤ K0 ∧ ∀ t, K0 ≤ t → colPay A xs (R.q t) = v := by
  have hcont : ∀ j, Continuous fun x : Fin n → ℝ => colPay A x j := by
    intro j; unfold colPay; fun_prop
  have hev : ∀ᶠ t in atTop, ∀ j, v < colPay A xs j → v < colPay A (R.xhat t) j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : v < colPay A xs j
    · have := ((hcont j).tendsto xs).comp hconv
      filter_upwards [this.eventually (lt_mem_nhds hj)] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hj
  obtain ⟨K, hK⟩ := (hev.and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨K, (hK K le_rfl).2, fun t ht => ?_⟩
  obtain ⟨hP, h1⟩ := hK t ht
  have hS : R.xhat t ∈ simplex n := R.xhat_mem_of_one_le h1
  obtain ⟨j0, hj0⟩ := hG.const_col
  have hle : colPay A (R.xhat t) (R.q t) ≤ v := (R.q_br t j0).trans_eq (colPay_const hS hj0)
  have hge := ((hG.V2 xs).1 hxs).2 (R.q t)
  by_contra hne
  have := hP (R.q t) (lt_of_le_of_ne hge (Ne.symm hne))
  linarith

end GameFacts

end ZeroSumFP
