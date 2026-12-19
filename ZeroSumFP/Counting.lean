/-
Copyright (c) 2026 Jaehong Moon. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import ZeroSumFP.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Logic.Function.Iterate

/-!
# The counting argument (`prop:boundary_instability`)

After time `K0`, Player 2 only plays columns that are tight at the limit `x*`; the
*deviations* (non-constant columns) accumulate in `S T = ∑_{dev} c_{q_t}`, and Player 1's
best responses are the maximisers of `Q T = u + S T` (`Counting.br_Q`). Since no convex
combination of the deviation columns is constant (`GameFacts.no_const`), the spread of
`S T` is at least `Δ₀ D(T)` (`D` = number of deviations), while each deviation moves a payoff
gap by at most `B`. Because every action is played in every window `[T, T + T/M)`
(`FPRun.quota`), `D` grows geometrically faster than `T` — impossible.

Unlike the paper we do not split into interior/boundary limits: the interior case is the
case with no tight non-constant column, which is excluded by `infinitely_many_dev`.
-/

public section

open Finset Set Filter Topology Metric
open scoped Classical

namespace ZeroSumFP

variable {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}

namespace Counting

variable (A) (v : ℝ) (R : FPRun A) (K0 : ℕ)

/-- Indicator of a deviation (a non-constant column) at time `t ≥ K0`. -/
noncomputable def ind (t : ℕ) : ℝ := if K0 ≤ t ∧ ¬ ∀ i, A i (R.q t) = v then 1 else 0

/-- Number of deviations in `[K0, T)`. -/
noncomputable def D (T : ℕ) : ℝ := ∑ t ∈ range T, ind A v R K0 t

/-- Sum of the deviation columns over `[K0, T)`. -/
noncomputable def S (T : ℕ) (i : Fin n) : ℝ := ∑ t ∈ range T, ind A v R K0 t * A i (R.q t)

/-- Player 1's effective cumulative payoff. -/
noncomputable def Q (T : ℕ) (i : Fin n) : ℝ := rowPay A (R.Y K0) i + S A v R K0 T i

/-- Number of deviations to column `j` in `[K0, T)`. -/
noncomputable def Nc (T : ℕ) (j : Fin m) : ℝ :=
  ∑ t ∈ range T, ind A v R K0 t * (if R.q t = j then 1 else 0)

variable {A v R K0}

lemma ind_cases (t : ℕ) : ind A v R K0 t = 0 ∨
    (ind A v R K0 t = 1 ∧ K0 ≤ t ∧ ¬ ∀ i, A i (R.q t) = v) := by
  unfold ind
  split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

lemma ind_nonneg (t : ℕ) : 0 ≤ ind A v R K0 t := by
  rcases ind_cases (A := A) (v := v) (R := R) (K0 := K0) t with h | h
  · rw [h]
  · rw [h.1]; norm_num

lemma ind_le_one (t : ℕ) : ind A v R K0 t ≤ 1 := by
  rcases ind_cases (A := A) (v := v) (R := R) (K0 := K0) t with h | h
  · rw [h]; norm_num
  · rw [h.1]

lemma ind_of_lt {t : ℕ} (ht : t < K0) : ind A v R K0 t = 0 := by
  unfold ind
  split_ifs with h
  · omega
  · rfl

lemma ind_of_const {t : ℕ} (h : ∀ i, A i (R.q t) = v) : ind A v R K0 t = 0 := by
  unfold ind
  split_ifs with h'
  · exact absurd h h'.2
  · rfl

lemma ind_of_dev {t : ℕ} (ht : K0 ≤ t) (h : ¬ ∀ i, A i (R.q t) = v) : ind A v R K0 t = 1 := by
  unfold ind
  split_ifs with h'
  · rfl
  · exact absurd ⟨ht, h⟩ h'

lemma D_succ (T : ℕ) : D A v R K0 (T + 1) = D A v R K0 T + ind A v R K0 T := by
  simp [D, Finset.sum_range_succ]

lemma Q_succ (T : ℕ) (i : Fin n) :
    Q A v R K0 (T + 1) i = Q A v R K0 T i + ind A v R K0 T * A i (R.q T) := by
  simp [Q, S, Finset.sum_range_succ, add_assoc]

lemma D_nonneg (T : ℕ) : 0 ≤ D A v R K0 T := Finset.sum_nonneg fun t _ => ind_nonneg t

lemma D_mono {T τ : ℕ} (h : T ≤ τ) : D A v R K0 T ≤ D A v R K0 τ := by
  induction τ, h using Nat.le_induction with
  | base => exact le_rfl
  | succ τ _ ih => rw [D_succ]; linarith [ind_nonneg (A := A) (v := v) (R := R) (K0 := K0) τ]

lemma D_le (T : ℕ) : D A v R K0 T ≤ T := by
  induction T with
  | zero => simp [D]
  | succ T ih =>
    rw [D_succ]; push_cast
    linarith [ind_le_one (A := A) (v := v) (R := R) (K0 := K0) T]

/-- Player 1's payoffs differ from `Q` by a constant after `K0`. -/
lemma shift {T : ℕ} (hT : K0 ≤ T) :
    ∃ s : ℝ, ∀ i, rowPay A (R.Y T) i = Q A v R K0 T i + s := by
  induction T, hT using Nat.le_induction with
  | base =>
    refine ⟨0, fun i => ?_⟩
    have : S A v R K0 K0 i = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [ind_of_lt (mem_range.1 ht), zero_mul]
    simp [Q, this]
  | succ T hT ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases hJ : ∀ i, A i (R.q T) = v
    · refine ⟨s + v, fun i => ?_⟩
      rw [R.Y_succ, rowPay_add, rowPay_single, hs, Q_succ, ind_of_const hJ, hJ i]
      ring
    · refine ⟨s, fun i => ?_⟩
      rw [R.Y_succ, rowPay_add, rowPay_single, hs, Q_succ, ind_of_dev hT hJ]
      ring

lemma br_Q {T : ℕ} (hT : K0 ≤ T) (l : Fin n) : Q A v R K0 T l ≤ Q A v R K0 T (R.p T) := by
  obtain ⟨s, hs⟩ := shift (A := A) (v := v) (R := R) hT
  have := R.p_br_Y T l
  rw [hs, hs] at this
  linarith

/-- A payoff gap changes by at most `B` per deviation. -/
lemma climb {B : ℝ} (hB : ∀ l jj i, |A l i - A jj i| ≤ B) {T τ : ℕ} (h : T ≤ τ)
    (l jj : Fin n) :
    -B * (D A v R K0 τ - D A v R K0 T) ≤
      (Q A v R K0 τ l - Q A v R K0 τ jj) - (Q A v R K0 T l - Q A v R K0 T jj) := by
  induction τ, h using Nat.le_induction with
  | base => simp
  | succ τ _ ih =>
    rw [Q_succ, Q_succ, D_succ]
    have hlow : -B * ind A v R K0 τ ≤ ind A v R K0 τ * (A l (R.q τ) - A jj (R.q τ)) := by
      rcases ind_cases (A := A) (v := v) (R := R) (K0 := K0) τ with h0 | ⟨h1, -⟩
      · simp [h0]
      · rw [h1]
        have := neg_abs_le (A l (R.q τ) - A jj (R.q τ))
        linarith [hB l jj (R.q τ)]
    nlinarith

lemma S_eq (T : ℕ) (i : Fin n) : S A v R K0 T i = ∑ j, Nc A v R K0 T j * A i j := by
  simp only [S, Nc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Finset.sum_ite_eq, ite_mul]

lemma sum_Nc (T : ℕ) : ∑ j, Nc A v R K0 T j = D A v R K0 T := by
  simp only [Nc, D]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [← Finset.mul_sum]

lemma Nc_nonneg (T : ℕ) (j : Fin m) : 0 ≤ Nc A v R K0 T j :=
  Finset.sum_nonneg fun t _ => mul_nonneg (ind_nonneg t) (by split_ifs <;> norm_num)

lemma Nc_support {T : ℕ} {j : Fin m} (h : Nc A v R K0 T j ≠ 0) :
    ∃ t, K0 ≤ t ∧ (¬ ∀ i, A i (R.q t) = v) ∧ R.q t = j := by
  by_contra hcon
  apply h
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases ind_cases (A := A) (v := v) (R := R) (K0 := K0) t with h0 | ⟨h1, ht, hJ⟩
  · simp [h0]
  · have : R.q t ≠ j := fun hq => hcon ⟨t, ht, hJ, hq⟩
    simp [this]

end Counting

open Counting

namespace GameFacts

variable {v : ℝ} (hG : GameFacts A v)
include hG

/-- **Main theorem, dynamical part.** For a game with `GameFacts A v` and `n ≥ 2`, an FP
trajectory started outside `N_x` does not converge to any point of `N_x`. -/
theorem not_tendsto (R : FPRun A) (hn : 2 ≤ n) (hx0 : R.xhat 0 ∉ NEx A)
    {xs : Fin n → ℝ} (hxs : xs ∈ NEx A) : ¬ Tendsto R.xhat atTop (𝓝 xs) := by
  intro hconv
  obtain ⟨K0, -, htight⟩ := hG.eventually_tight R hxs hconv
  have hdev := hG.infinitely_many_dev R hn hx0 hxs hconv
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the compact set of deviation mixtures
  let P : Fin m → Prop := fun j => colPay A xs j = v ∧ ¬ ∀ i, A i j = v
  let Kset : Set (Fin m → ℝ) := {θ | (∀ j, 0 ≤ θ j) ∧ ∑ j, θ j = 1 ∧ ∀ j, ¬ P j → θ j = 0}
  let i0 : Fin n := ⟨0, by omega⟩
  let hf : (Fin n → ℝ) → ℝ := fun w => ∑ i, |w i - w i0|
  let F : (Fin m → ℝ) → ℝ := fun θ => hf (fun i => ∑ j, θ j * A i j)
  have hFc : Continuous F := by
    show Continuous fun θ : Fin m → ℝ => ∑ i, |∑ j, θ j * A i j - ∑ j, θ j * A i0 j|
    fun_prop
  have hKcl : IsClosed Kset := by
    have e : Kset = (⋂ j, {θ : Fin m → ℝ | 0 ≤ θ j}) ∩
        ({θ | ∑ j, θ j = 1} ∩ ⋂ j, {θ : Fin m → ℝ | ¬ P j → θ j = 0}) := by
      ext θ; simp [Kset]
    rw [e]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun j => ?_))
    by_cases h : P j
    · simp [h]
    · simpa [h] using isClosed_eq (continuous_apply j) continuous_const
  have hKbd : Bornology.IsBounded Kset := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    intro θ hθ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hθ.1 j)]
    rw [← hθ.2.1]
    exact Finset.single_le_sum (fun j _ => hθ.1 j) (mem_univ j)
  have hKc : IsCompact Kset := Metric.isCompact_of_isClosed_isBounded hKcl hKbd
  have hKne : Kset.Nonempty := by
    obtain ⟨t, ht, hJ⟩ := hdev K0
    refine ⟨Pi.single (R.q t) 1, fun j => ?_, by simp, fun j hj => ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · have hne : j ≠ R.q t := by
        rintro rfl
        exact hj ⟨htight t ht, hJ⟩
      exact Pi.single_eq_of_ne hne _
  obtain ⟨θs, hθs, hmin⟩ := hKc.exists_isMinOn hKne hFc.continuousOn
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hΔ0 : 0 < F θs := by
    rcases (hF0 θs).eq_or_lt with h | h
    · exfalso
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).1 h.symm
      refine hG.no_const xs hxs θs hθs.1 hθs.2.1 (fun j hj => ?_) ⟨∑ j, θs j * A i0 j, fun i => ?_⟩
      · by_contra hP
        exact hj (hθs.2.2 j hP)
      · exact sub_eq_zero.1 (abs_eq_zero.1 (hz i (mem_univ i)))
    · exact h
  set Δ0 := F θs with hΔ0def
  -- a bound on payoff differences
  set B : ℝ := 1 + 2 * ∑ l, ∑ i, |A l i| with hBdef
  have hBb : ∀ l i, |A l i| ≤ ∑ l, ∑ i, |A l i| := fun l i =>
    (Finset.single_le_sum (f := fun i => |A l i|) (fun i _ => abs_nonneg _) (mem_univ i)).trans
      (Finset.single_le_sum (f := fun l => ∑ i, |A l i|)
        (fun l _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (mem_univ l))
  have hB : ∀ l jj i, |A l i - A jj i| ≤ B := fun l jj i =>
    (abs_sub _ _).trans (by linarith [hBb l i, hBb jj i])
  have hBpos : 0 < B := by
    have : 0 ≤ ∑ l, ∑ i, |A l i| :=
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  -- spread of the cumulative payoffs
  set u := rowPay A (R.Y K0) with hudef
  have hu0 : 0 ≤ hf u := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hspread : ∀ T, Δ0 * D A v R K0 T - hf u ≤ hf (Q A v R K0 T) := by
    intro T
    have hQ0 : 0 ≤ hf (Q A v R K0 T) := Finset.sum_nonneg fun i _ => abs_nonneg _
    rcases (D_nonneg (A := A) (v := v) (R := R) (K0 := K0) T).eq_or_lt with hD | hD
    · rw [← hD]; linarith
    set θ : Fin m → ℝ := fun j => Nc A v R K0 T j / D A v R K0 T with hθdef
    have hθK : θ ∈ Kset := by
      refine ⟨fun j => div_nonneg (Nc_nonneg T j) hD.le, ?_, fun j hj => ?_⟩
      · rw [hθdef, ← Finset.sum_div, sum_Nc, div_self hD.ne']
      · by_contra hne
        have hNc : Nc A v R K0 T j ≠ 0 := fun h0 => hne (by simp [hθdef, h0])
        obtain ⟨t, ht, hJ, rfl⟩ := Nc_support hNc
        exact hj ⟨htight t ht, hJ⟩
    have hle : Δ0 ≤ F θ := isMinOn_iff.1 hmin θ hθK
    have hSeq : ∀ i, S A v R K0 T i = D A v R K0 T * ∑ j, θ j * A i j := by
      intro i
      rw [S_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hθdef]
      field_simp
    have hfS : hf (S A v R K0 T) = D A v R K0 T * F θ := by
      simp only [hf, F, hSeq, ← mul_sub, abs_mul, abs_of_pos hD, ← Finset.mul_sum]
    have hfS' : hf (S A v R K0 T) ≤ hf (Q A v R K0 T) + hf u := by
      simp only [hf, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have e : S A v R K0 T i - S A v R K0 T i0 =
          (Q A v R K0 T i - Q A v R K0 T i0) - (u i - u i0) := by
        simp only [Q, hudef]; ring
      rw [e]
      exact abs_sub _ _
    have := mul_le_mul_of_nonneg_left hle hD.le
    nlinarith
  -- a large gap between two actions
  have hgap : ∀ T, ∃ l jj, (Δ0 * D A v R K0 T - hf u) / n ≤
      Q A v R K0 T l - Q A v R K0 T jj := by
    intro T
    by_contra hcon
    push Not at hcon
    have hlt : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        |Q A v R K0 T i - Q A v R K0 T i0| < (Δ0 * D A v R K0 T - hf u) / n := by
      intro i _
      rw [abs_sub_lt_iff]
      exact ⟨hcon i i0, hcon i0 i⟩
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨i0, mem_univ _⟩ hlt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hnpos.ne'] at hsum
    have := hspread T
    simp only [hf] at this
    linarith
  -- the growth rate
  set d : ℝ := Δ0 / (2 * n * B) with hddef
  have hd : 0 < d := by positivity
  set M : ℕ := ⌈1 / d⌉₊ + 1 with hMdef
  have hMpos : (0 : ℝ) < M := by positivity
  have hMd : 1 / (M : ℝ) < d := by
    rw [one_div_lt hMpos hd]
    have := Nat.le_ceil (1 / d)
    rw [hMdef]; push_cast; linarith
  have hq : ∀ᶠ T in atTop, ∀ j, ∃ τ, T ≤ τ ∧ τ < T + T / M ∧ R.p τ = j :=
    Filter.eventually_all.2 fun j => R.quota hconv j (hG.mixed xs hxs j) M (by omega)
  obtain ⟨T1, hT1⟩ := (hq.and (eventually_ge_atTop K0)).exists_forall_of_atTop
  -- `D` is unbounded
  have hunb : ∀ N : ℕ, ∃ T, (N : ℝ) ≤ D A v R K0 T := by
    intro N
    induction N with
    | zero => exact ⟨0, by simp [D]⟩
    | succ N ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, ht, hJ⟩ := hdev (max T K0)
      refine ⟨t + 1, ?_⟩
      rw [D_succ, ind_of_dev ((le_max_right _ _).trans ht) hJ]
      have := D_mono (A := A) (v := v) (R := R) (K0 := K0) ((le_max_left T K0).trans ht)
      push_cast
      linarith
  obtain ⟨N2, hN2⟩ := exists_nat_ge (max 1 (2 * hf u / Δ0))
  obtain ⟨T2, hT2⟩ := hunb N2
  set T0 := max T1 T2 with hT0def
  have hDT0 : max 1 (2 * hf u / Δ0) ≤ D A v R K0 T0 :=
    hN2.trans (hT2.trans (D_mono (le_max_right _ _)))
  have hinc : ∀ T, T0 ≤ T →
      D A v R K0 T + d * D A v R K0 T ≤ D A v R K0 (T + T / M) := by
    intro T hT
    obtain ⟨hqT, hKT⟩ := hT1 T ((le_max_left _ _).trans hT)
    have hDT : max 1 (2 * hf u / Δ0) ≤ D A v R K0 T := hDT0.trans (D_mono hT)
    obtain ⟨l, jj, hlj⟩ := hgap T
    obtain ⟨τ, hτ1, hτ2, hτp⟩ := hqT jj
    have hbr := br_Q (A := A) (v := v) (R := R) (hKT.trans hτ1) l
    rw [hτp] at hbr
    have hcl := climb (A := A) (v := v) (R := R) (K0 := K0) hB hτ1 l jj
    have hmono := D_mono (A := A) (v := v) (R := R) (K0 := K0) hτ2.le
    have h2hu : 2 * hf u ≤ Δ0 * D A v R K0 T := by
      have := (le_max_right _ _).trans hDT
      rw [div_le_iff₀ hΔ0] at this
      linarith
    have key : Δ0 * D A v R K0 T / 2 / n ≤
        B * (D A v R K0 (T + T / M) - D A v R K0 T) := by
      have h1 : Δ0 * D A v R K0 T / 2 / n ≤ (Δ0 * D A v R K0 T - hf u) / n := by
        apply div_le_div_of_nonneg_right _ hnpos.le
        linarith
      have h3 : B * (D A v R K0 τ - D A v R K0 T) ≤
          B * (D A v R K0 (T + T / M) - D A v R K0 T) :=
        mul_le_mul_of_nonneg_left (by linarith) hBpos.le
      nlinarith
    have e : d * D A v R K0 T = (Δ0 * D A v R K0 T / 2 / n) / B := by
      rw [hddef]; field_simp
    have : d * D A v R K0 T ≤ D A v R K0 (T + T / M) - D A v R K0 T := by
      rw [e, div_le_iff₀ hBpos]
      linarith
    linarith
  -- iterate the window map
  let g : ℕ → ℕ := fun T => T + T / M
  have hTn : ∀ N, T0 ≤ g^[N] T0 := by
    intro N
    induction N with
    | zero => exact le_rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Nat.le_add_right _ _)
  have hDgrow : ∀ N, (1 + d) ^ N ≤ D A v R K0 (g^[N] T0) := by
    intro N
    induction N with
    | zero => simpa using (le_max_left _ _).trans hDT0
    | succ N ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have h1 := hinc _ (hTn N)
      have h2 := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + d)
      simp only [g] at h1 ⊢
      nlinarith
  have hTgrow : ∀ N, ((g^[N] T0 : ℕ) : ℝ) ≤ (1 + 1 / (M : ℝ)) ^ N * T0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have hdiv : (((g^[N] T0) / M : ℕ) : ℝ) ≤ ((g^[N] T0 : ℕ) : ℝ) / M := Nat.cast_div_le
      have hpos : (0 : ℝ) ≤ 1 + 1 / (M : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_right ih hpos
      simp only [g]
      push_cast
      have : ((g^[N] T0 : ℕ) : ℝ) + ((g^[N] T0 : ℕ) : ℝ) / M =
          ((g^[N] T0 : ℕ) : ℝ) * (1 + 1 / (M : ℝ)) := by ring
      nlinarith
  have hr : 1 < (1 + d) / (1 + 1 / (M : ℝ)) := by
    rw [one_lt_div (by positivity)]
    linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T0 : ℝ) hr
  rw [div_pow, lt_div_iff₀ (by positivity)] at hN
  have := (hDgrow N).trans ((D_le _).trans (hTgrow N))
  nlinarith

end GameFacts

end ZeroSumFP
