/-
Copyright (c) 2026 Jaehong Moon. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Zero-sum fictitious play: definitions

Source: J. Moon, *Zero-Sum Fictitious Play Cannot Converge to a Point* (arXiv:2604.07544,
GEB submission TeX `manuscript.tex`).

* `simplex n` — `S_n`.
* `colPay A x j = c_jᵀ x`, `rowPay A y i = r_iᵀ y`.
* `NEx A` — Player 1's equilibrium set: maximizers of `x ↦ min_j c_jᵀ x` over `S_n`
  (`eq:lp_duality_x`).
* `embed n` — the inverse of the paper's chart `aff(S_n) → ℝ^{n-1}`,
  `(x_1,…,x_n) ↦ (x_1,…,x_{n-1})`; the paper's measure is `μ U = volume (embed n ⁻¹' U)`.
* `FPRun A` — one realisation of FP (`eq:dynamics`) under an arbitrary tie-breaking rule:
  any pair of action sequences that are best responses at every step.
* `NoStrictlyDominated A` — Assumption 0.
-/

@[expose] public section

open Finset

namespace ZeroSumFP

variable {n m : ℕ}

/-- The probability simplex `S_n`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Payoff of column `j` against Player 1's mixed strategy: `c_jᵀ x`. -/
def colPay (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i, x i * A i j

/-- Payoff of row `i` against Player 2's mixed strategy: `r_iᵀ y`. -/
def rowPay (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, A i j * y j

/-- Player 1's equilibrium set `N_x`: the solutions of `max_{x ∈ S_n} min_j c_jᵀ x`.
`x` is optimal iff for every `x' ∈ S_n` some column `j'` satisfies
`c_{j'}ᵀ x' ≤ c_jᵀ x` for all `j`, i.e. `min_j c_jᵀ x' ≤ min_j c_jᵀ x`. -/
def NEx (A : Matrix (Fin n) (Fin m) ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ simplex n ∧ ∀ x' ∈ simplex n, ∃ j', ∀ j, colPay A x' j' ≤ colPay A x j}

/-- Inverse of the chart `(x_1,…,x_n) ↦ (x_1,…,x_{n-1})` of `aff(S_n)`:
`z ↦ (z_1, …, z_{n-1}, 1 - ∑ z_k)`. -/
def embed (n : ℕ) (z : Fin (n - 1) → ℝ) : Fin n → ℝ := fun i =>
  if h : (i : ℕ) < n - 1 then z ⟨i, h⟩ else 1 - ∑ k, z k

/-- The measure `μ` on `aff(S_n)` used in the paper (Lebesgue measure on `ℝ^{n-1}`
transported by the chart). -/
noncomputable def muS (n : ℕ) (U : Set (Fin n → ℝ)) : ENNReal :=
  MeasureTheory.volume (embed n ⁻¹' U)

/-- One FP trajectory (`eq:dynamics`). `p k`, `q k` are the actions played at step `k`;
they are required to be best responses to the current empirical strategies, which allows
every tie-breaking rule (deterministic, state-dependent or random — one sample path).
Priors: `x̂(0) ∈ S_n` if `k₁ > 0` and `x̂(0) = 0` if `k₁ = 0` (same for Player 2);
the best response to `0` is every action, which is what the conditions below give. -/
structure FPRun (A : Matrix (Fin n) (Fin m) ℝ) where
  /-- Player 1's prior weight `k₁ ≥ 0`. -/
  k1 : ℝ
  /-- Player 2's prior weight `k₂ ≥ 0`. -/
  k2 : ℝ
  k1_nonneg : 0 ≤ k1
  k2_nonneg : 0 ≤ k2
  /-- Player 1's actions. -/
  p : ℕ → Fin n
  /-- Player 2's actions. -/
  q : ℕ → Fin m
  /-- Player 1's empirical strategy `x̂(k)`. -/
  xhat : ℕ → Fin n → ℝ
  /-- Player 2's empirical strategy `ŷ(k)`. -/
  yhat : ℕ → Fin m → ℝ
  x0_pos : 0 < k1 → xhat 0 ∈ simplex n
  x0_zero : k1 = 0 → xhat 0 = 0
  y0_pos : 0 < k2 → yhat 0 ∈ simplex m
  y0_zero : k2 = 0 → yhat 0 = 0
  xhat_succ : ∀ k : ℕ, xhat (k + 1) =
    ((k : ℝ) + k1 + 1)⁻¹ • (((k : ℝ) + k1) • xhat k + Pi.single (p k) 1)
  yhat_succ : ∀ k : ℕ, yhat (k + 1) =
    ((k : ℝ) + k2 + 1)⁻¹ • (((k : ℝ) + k2) • yhat k + Pi.single (q k) 1)
  /-- `p k ∈ BR_x(ŷ(k)) = argmax_i r_iᵀ ŷ(k)`. -/
  p_br : ∀ k i, rowPay A (yhat k) i ≤ rowPay A (yhat k) (p k)
  /-- `q k ∈ BR_y(x̂(k)) = argmin_j c_jᵀ x̂(k)`. -/
  q_br : ∀ k j, colPay A (xhat k) (q k) ≤ colPay A (xhat k) j

/-- Assumption 0: neither player has a strictly dominated action (by a mixed strategy).
Player 1 maximizes `xᵀAy`, Player 2 minimizes it. -/
def NoStrictlyDominated (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i, ¬ ∃ x ∈ simplex n, ∀ j, A i j < colPay A x j) ∧
  (∀ j, ¬ ∃ y ∈ simplex m, ∀ i, rowPay A y i < A i j)

end ZeroSumFP
