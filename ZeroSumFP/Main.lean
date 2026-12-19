/-
Copyright (c) 2026 Jaehong Moon. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import ZeroSumFP.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Theorem `thm:non_convergence` and the degenerate case `n = 1`

* `not_tendsto_of_assumptions` — for `n ≥ 2`, Assumptions 1–2 and `x̂(0) ∉ N_x`, the empirical
  strategy of Player 1 does not converge to any point of `N_x` (Assumption 0 is not needed).
* `thm_non_convergence` — the paper's statement verbatim (with Assumption 0), plus `n ≥ 2`.
* `not_tendsto_no_prior` — the no-prior case `k₁ = 0`.
* `counterexample_n_one` — **the statement fails for `n = 1`**: `A = (0) ∈ ℝ^{1×1}` satisfies
  Assumptions 0–2, `x̂(0) = 0 ∉ N_x`, yet `x̂(k) = (1)` for `k ≥ 1`.
* `FPRun.ofBR`, `nonvacuous` — FP runs exist for every game, and the paper's example
  `eq:2by2_mult_ne` satisfies Assumptions 0–2, so the headline theorem is not vacuous.
-/

public section

open Finset Set Filter Topology

namespace ZeroSumFP

variable {n m : ℕ}

/-- **`thm:non_convergence`** (repaired: `n ≥ 2`; Assumption 0 dropped). -/
theorem not_tendsto_of_assumptions (A : Matrix (Fin n) (Fin m) ℝ) (hn : 2 ≤ n)
    (hA1 : 0 < muS n (NEx A)) (hA2 : ∀ x ∈ NEx A, ∀ i, 0 < x i)
    (R : FPRun A) (hx0 : R.xhat 0 ∉ NEx A) {xs : Fin n → ℝ} (hxs : xs ∈ NEx A) :
    ¬ Tendsto R.xhat atTop (𝓝 xs) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, hG⟩ := gameFacts_of_assumptions A hA1 hA2
  exact hG.not_tendsto R hn hx0 hxs

/-- **`thm:non_convergence`** with the paper's hypotheses (Assumptions 0, 1, 2) and the
missing hypothesis `n ≥ 2`. Assumption 0 is not used (see `not_tendsto_of_assumptions`). -/
@[nolint unusedArguments]
theorem thm_non_convergence (A : Matrix (Fin n) (Fin m) ℝ) (hn : 2 ≤ n)
    (_hA0 : NoStrictlyDominated A) (hA1 : 0 < muS n (NEx A))
    (hA2 : ∀ x ∈ NEx A, ∀ i, 0 < x i) (R : FPRun A) (hx0 : R.xhat 0 ∉ NEx A)
    {xs : Fin n → ℝ} (hxs : xs ∈ NEx A) : ¬ Tendsto R.xhat atTop (𝓝 xs) :=
  not_tendsto_of_assumptions A hn hA1 hA2 R hx0 hxs

lemma zero_not_mem_NEx (A : Matrix (Fin n) (Fin m) ℝ) : (0 : Fin n → ℝ) ∉ NEx A := by
  intro h
  have := h.1.2
  simp at this

/-- The no-prior case `k₁ = 0` (`x̂(0) = 0`). -/
theorem not_tendsto_no_prior (A : Matrix (Fin n) (Fin m) ℝ) (hn : 2 ≤ n)
    (hA1 : 0 < muS n (NEx A)) (hA2 : ∀ x ∈ NEx A, ∀ i, 0 < x i)
    (R : FPRun A) (hk1 : R.k1 = 0) {xs : Fin n → ℝ} (hxs : xs ∈ NEx A) :
    ¬ Tendsto R.xhat atTop (𝓝 xs) :=
  not_tendsto_of_assumptions A hn hA1 hA2 R (by rw [R.x0_zero hk1]; exact zero_not_mem_NEx A)
    hxs

/-! ### The degenerate case `n = 1` -/

/-- FP for the `1 × 1` game `A = (0)` with no priors: `x̂(0) = 0`, `x̂(k) = (1)` for `k ≥ 1`. -/
noncomputable def oneRun : FPRun (0 : Matrix (Fin 1) (Fin 1) ℝ) where
  k1 := 0
  k2 := 0
  k1_nonneg := le_rfl
  k2_nonneg := le_rfl
  p := fun _ => 0
  q := fun _ => 0
  xhat := fun k => if k = 0 then 0 else 1
  yhat := fun k => if k = 0 then 0 else 1
  x0_pos := fun h => absurd h (lt_irrefl 0)
  x0_zero := fun _ => by simp
  y0_pos := fun h => absurd h (lt_irrefl 0)
  y0_zero := fun _ => by simp
  xhat_succ := by
    intro k
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases k with _ | k
    · simp
    · simp only [Nat.add_one_ne_zero, ite_false, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
        smul_eq_mul, Pi.single_eq_same]
      push_cast
      field_simp
  yhat_succ := by
    intro k
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases k with _ | k
    · simp
    · simp only [Nat.add_one_ne_zero, ite_false, Pi.smul_apply, Pi.add_apply, Pi.one_apply,
        smul_eq_mul, Pi.single_eq_same]
      push_cast
      field_simp
  p_br := fun k i => by rw [Subsingleton.elim i 0]
  q_br := fun k j => by rw [Subsingleton.elim j 0]

lemma colPay_zero (x : Fin n → ℝ) (j : Fin m) : colPay (0 : Matrix (Fin n) (Fin m) ℝ) x j = 0 := by
  simp [colPay]

lemma rowPay_zero (y : Fin m → ℝ) (i : Fin n) : rowPay (0 : Matrix (Fin n) (Fin m) ℝ) y i = 0 := by
  simp [rowPay]

lemma one_mem_NEx_zero : (1 : Fin 1 → ℝ) ∈ NEx (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
  ⟨⟨fun _ => zero_le_one, by simp⟩, fun _ _ => ⟨0, fun j => by simp [colPay_zero]⟩⟩

/-- **The theorem fails for `n = 1`.** The game `A = (0) ∈ ℝ^{1×1}` satisfies Assumptions 0, 1
(`μ` is the Dirac mass on `ℝ⁰`) and 2 (the only strategy `(1)` is fully mixed), Player 1
starts with no prior, `x̂(0) = 0 ∉ N_x`, and yet `x̂(k) → (1) ∈ N_x`.
In the paper's proof, the step that fails is `x̂(1) ∈ ∂S_n` in
`prop:interior_instability` (a pure strategy is fully mixed when `n = 1`). -/
theorem counterexample_n_one :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (R : FPRun A) (xs : Fin 1 → ℝ),
      NoStrictlyDominated A ∧ 0 < muS 1 (NEx A) ∧ (∀ x ∈ NEx A, ∀ i, 0 < x i) ∧
      R.k1 = 0 ∧ R.xhat 0 ∉ NEx A ∧ xs ∈ NEx A ∧ Tendsto R.xhat atTop (𝓝 xs) := by
  refine ⟨0, oneRun, 1, ⟨?_, ?_⟩, ?_, ?_, rfl, ?_, one_mem_NEx_zero, ?_⟩
  · rintro i ⟨x, -, hx⟩
    have := hx 0
    simp [colPay_zero] at this
  · rintro j ⟨y, -, hy⟩
    have := hy 0
    simp [rowPay_zero] at this
  · -- the chart preimage is all of `ℝ⁰`
    have hpre : embed 1 ⁻¹' NEx (0 : Matrix (Fin 1) (Fin 1) ℝ) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      have : embed 1 z = 1 := by
        funext i
        simp [embed]
      rw [Set.mem_preimage, this]
      exact one_mem_NEx_zero
    rw [muS, hpre]
    exact isOpen_univ.measure_pos _ Set.univ_nonempty
  · intro x hx i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := hx.1.2
    simp at this
    rw [this]; norm_num
  · have : oneRun.xhat 0 = 0 := by simp [oneRun]
    rw [this]
    exact zero_not_mem_NEx _
  · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    simp [oneRun, show k ≠ 0 by omega]

/-! ### Non-vacuity -/

section NonVacuity

variable (A : Matrix (Fin n) (Fin m) ℝ)

/-- A best response of Player 1 (some maximiser of `r_iᵀ y`). -/
noncomputable def brx (hn : 0 < n) (y : Fin m → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image univ (rowPay A y) ⟨⟨0, hn⟩, mem_univ _⟩)

lemma brx_spec (hn : 0 < n) (y : Fin m → ℝ) (i : Fin n) :
    rowPay A y i ≤ rowPay A y (brx A hn y) :=
  (Classical.choose_spec (Finset.exists_max_image univ (rowPay A y)
    ⟨⟨0, hn⟩, mem_univ _⟩)).2 i (mem_univ _)

/-- A best response of Player 2 (some minimiser of `c_jᵀ x`). -/
noncomputable def bry (hm : 0 < m) (x : Fin n → ℝ) : Fin m :=
  Classical.choose (Finset.exists_min_image univ (colPay A x) ⟨⟨0, hm⟩, mem_univ _⟩)

lemma bry_spec (hm : 0 < m) (x : Fin n → ℝ) (j : Fin m) :
    colPay A x (bry A hm x) ≤ colPay A x j :=
  (Classical.choose_spec (Finset.exists_min_image univ (colPay A x)
    ⟨⟨0, hm⟩, mem_univ _⟩)).2 j (mem_univ _)

/-- The no-prior FP state sequence with a fixed (choice-based) tie-breaking rule. -/
noncomputable def brState (hn : 0 < n) (hm : 0 < m) : ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => (0, 0)
  | k + 1 =>
    (((k : ℝ) + 0 + 1)⁻¹ • (((k : ℝ) + 0) • (brState hn hm k).1 +
        Pi.single (brx A hn (brState hn hm k).2) 1),
     ((k : ℝ) + 0 + 1)⁻¹ • (((k : ℝ) + 0) • (brState hn hm k).2 +
        Pi.single (bry A hm (brState hn hm k).1) 1))

/-- FP runs exist for every game (no priors). -/
noncomputable def FPRun.ofBR (hn : 0 < n) (hm : 0 < m) : FPRun A where
  k1 := 0
  k2 := 0
  k1_nonneg := le_rfl
  k2_nonneg := le_rfl
  p := fun k => brx A hn (brState A hn hm k).2
  q := fun k => bry A hm (brState A hn hm k).1
  xhat := fun k => (brState A hn hm k).1
  yhat := fun k => (brState A hn hm k).2
  x0_pos := fun h => absurd h (lt_irrefl 0)
  x0_zero := fun _ => rfl
  y0_pos := fun h => absurd h (lt_irrefl 0)
  y0_zero := fun _ => rfl
  xhat_succ := fun _ => rfl
  yhat_succ := fun _ => rfl
  p_br := fun _ i => brx_spec A hn _ i
  q_br := fun _ j => bry_spec A hm _ j

end NonVacuity

/-- The paper's example `eq:2by2_mult_ne`, `Ã = [[1, 0, 1/4], [0, 1, 1/4]]`. -/
noncomputable def exampleA : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1 / 4; 0, 1, 1 / 4]

/-- Non-vacuity: `exampleA` satisfies Assumptions 0–2 and admits an FP run started outside
`N_x`, so `not_tendsto_of_assumptions` applies to a genuine instance. -/
lemma colPay_exampleA (x : Fin 2 → ℝ) :
    colPay exampleA x 0 = x 0 ∧ colPay exampleA x 1 = x 1 ∧
      colPay exampleA x 2 = (x 0 + x 1) / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [colPay, Fin.sum_univ_two, exampleA] <;> ring

lemma rowPay_exampleA (y : Fin 3 → ℝ) :
    rowPay exampleA y 0 = y 0 + y 2 / 4 ∧ rowPay exampleA y 1 = y 1 + y 2 / 4 := by
  refine ⟨?_, ?_⟩ <;> simp [rowPay, Fin.sum_univ_three, exampleA] <;> ring

theorem nonvacuous :
    NoStrictlyDominated exampleA ∧ 0 < muS 2 (NEx exampleA) ∧
      (∀ x ∈ NEx exampleA, ∀ i, 0 < x i) ∧
      ∃ R : FPRun exampleA, R.xhat 0 ∉ NEx exampleA := by
  have hsum2 : ∀ x ∈ simplex 2, x 0 + x 1 = 1 := fun x hx => by
    have := hx.2; rwa [Fin.sum_univ_two] at this
  -- `N_x` contains every `x` with `x₀, x₁ ≥ 1/4` (column 2 pays `1/4` to everybody)
  have hmem : ∀ x ∈ simplex 2, 1 / 4 ≤ x 0 → 1 / 4 ≤ x 1 → x ∈ NEx exampleA := by
    intro x hx h0 h1
    refine ⟨hx, fun x' hx' => ⟨2, fun j => ?_⟩⟩
    obtain ⟨c0, c1, c2⟩ := colPay_exampleA x
    obtain ⟨-, -, c2'⟩ := colPay_exampleA x'
    have := hsum2 x hx
    have := hsum2 x' hx'
    fin_cases j
    · simp only [Fin.zero_eta, c0, c2']; linarith
    · simp only [Fin.mk_one, c1, c2']; linarith
    · simp only [Fin.reduceFinMk, c2, c2']; linarith
  have hlow : ∀ x ∈ NEx exampleA, 1 / 4 ≤ x 0 ∧ 1 / 4 ≤ x 1 := by
    intro x hx
    have hh : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ simplex 2 :=
      ⟨fun _ => by norm_num, by norm_num⟩
    obtain ⟨j', hj'⟩ := hx.2 _ hh
    have hq : 1 / 4 ≤ colPay exampleA (fun _ => 1 / 2) j' := by
      obtain ⟨c0, c1, c2⟩ := colPay_exampleA (fun _ : Fin 2 => (1 / 2 : ℝ))
      fin_cases j'
      · simp only [Fin.zero_eta, c0]; norm_num
      · simp only [Fin.mk_one, c1]; norm_num
      · simp only [Fin.reduceFinMk, c2]; norm_num
    obtain ⟨c0, c1, -⟩ := colPay_exampleA x
    exact ⟨c0 ▸ hq.trans (hj' 0), c1 ▸ hq.trans (hj' 1)⟩
  refine ⟨⟨fun i ⟨x, hx, hdom⟩ => ?_, fun j ⟨y, hy, hdom⟩ => ?_⟩, ?_, ?_, ?_⟩
  · -- Player 1: no row is strictly dominated
    have hs := hsum2 x hx
    obtain ⟨c0, c1, -⟩ := colPay_exampleA x
    have h0 := hdom 0
    have h1 := hdom 1
    rw [c0] at h0
    rw [c1] at h1
    fin_cases i <;> simp [exampleA] at h0 h1 <;> linarith [hx.1 0, hx.1 1]
  · -- Player 2: no column is strictly dominated
    have hs := hy.2
    simp only [Fin.sum_univ_three] at hs
    obtain ⟨r0, r1⟩ := rowPay_exampleA y
    have h0 := hdom 0
    have h1 := hdom 1
    rw [r0] at h0
    rw [r1] at h1
    fin_cases j <;> simp [exampleA] at h0 h1 <;> linarith [hy.1 0, hy.1 1, hy.1 2]
  · -- positive measure: an open set of the chart lies in the preimage
    let U : Set (Fin (2 - 1) → ℝ) := {z | 1 / 4 < z 0 ∧ z 0 < 3 / 4}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    have hUne : U.Nonempty := ⟨fun _ => 1 / 2, by norm_num [U]⟩
    have hsub : U ⊆ embed 2 ⁻¹' NEx exampleA := by
      intro z hz
      have e0 : embed 2 z 0 = z 0 := by simp [embed]
      have e1 : embed 2 z 1 = 1 - z 0 := by simp [embed]
      have hS : embed 2 z ∈ simplex 2 := by
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i
          · simp only [Fin.zero_eta, e0]; linarith [hz.1]
          · simp only [Fin.mk_one, e1]; linarith [hz.2]
        · rw [Fin.sum_univ_two, e0, e1]; ring
      exact hmem _ hS (by rw [e0]; linarith [hz.1]) (by rw [e1]; linarith [hz.2])
    exact (hU.measure_pos _ hUne).trans_le (MeasureTheory.measure_mono hsub)
  · intro x hx i
    obtain ⟨h0, h1⟩ := hlow x hx
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  · exact ⟨FPRun.ofBR exampleA (by norm_num) (by norm_num), zero_not_mem_NEx _⟩

end ZeroSumFP
