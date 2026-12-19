# Zero-Sum Fictitious Play: a Lean 4 formalization

This repository contains a Lean 4 / Mathlib formalization of the main theorem of

> J. Moon, *When Zero-Sum Fictitious Play Cannot Converge to a Point*
> (arXiv:2604.07544; revised version submitted to *Games and Economic Behavior*).

## Main result

`ZeroSumFP.not_tendsto_of_assumptions` (in `ZeroSumFP/Main.lean`) formalizes Theorem 1
of the paper:

> Let `n ≥ 2` and let `A ∈ ℝ^{n×m}` be the payoff matrix of a zero-sum game such that
> Player 1's equilibrium set `N_x` has positive measure (Assumption 1) and consists only
> of fully mixed strategies (Assumption 2). If Player 1's initial empirical strategy
> `x̂(0)` lies outside `N_x`, then, under any tie-breaking rule, Player 1's empirical
> strategy under fictitious play does not converge to any point of `N_x`.

The definitions follow Section 2 of the paper:

- `NEx A` is the set of maximizers of `x ↦ min_j c_jᵀ x` over the simplex `S_n`;
- the measure on `S_n` is Lebesgue measure on `ℝ^{n-1}` transported by the chart
  `(x_1, …, x_n) ↦ (x_1, …, x_{n-1})` (`muS`);
- `FPRun A` is one fictitious-play trajectory with real prior weights `k₁, k₂ ≥ 0`. Any pair
  of action sequences that are best responses at every step is allowed, so every
  tie-breaking rule (state-dependent, history-dependent or randomized, one sample path at
  a time) is covered.

## Contents

| File | Contents | Paper (revised version) |
|---|---|---|
| `ZeroSumFP/Basic.lean` | simplex, payoffs, `N_x`, measure, FP trajectories | Section 2 |
| `ZeroSumFP/Structure.lean` | value, constant column, no constant mixture of tight columns | Proposition 2, Lemma 4 |
| `ZeroSumFP/Dynamics.lean` | best-response columns, inertia, no complete tie, infinitely many deviations, quota | Lemmas 2, 6, 8; Proposition 3 |
| `ZeroSumFP/Counting.lean` | counting argument | Proposition 4 |
| `ZeroSumFP/Main.lean` | main theorem, no-prior case, `n = 1` counterexample, non-vacuity | Theorem 1 |

Additional results:

- `not_tendsto_no_prior`: the case `k₁ = 0`.
- `counterexample_n_one`: the hypothesis `n ≥ 2` cannot be dropped. For `A = (0) ∈ ℝ^{1×1}`
  with `k₁ = 0`, all other hypotheses hold, yet `x̂(k) = (1) ∈ N_x` for all `k ≥ 1`.
- `nonvacuous`: the `2 × 3` example of the paper satisfies the hypotheses, and FP
  trajectories starting outside `N_x` exist.
- `thm_non_convergence`: the same statement with the additional hypothesis of no strictly
  dominated actions (Assumption 0 of the original submission), which is not used.

Comments in the source refer to results by their LaTeX labels in the manuscript
(for example `thm:non_convergence`, `prop:interior_instability`).

### Relation to the proof in the paper

The formal proof follows the structure of the paper's proof and differs only in technical
details. It proves the absence of a constant mixture of tight columns (Lemma 4) directly,
without the minimax theorem; it treats all columns equal to `v·𝟙` together instead of
removing duplicates; it does not use Robinson's theorem; and it uses a slightly different
spread function and time windows in the counting argument. Proposition 1 of the paper and
the numerical experiments are not formalized.

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain` (Lean 4 v4.36.0) and Mathlib is pinned to `v4.36.0` in `lakefile.toml`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean CheckAxioms.lean   # list the axioms used by the main results
```

The development contains no `sorry`, and the main results depend only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Use of AI

This formalization was developed with the assistance of Claude Opus 5.5 (Anthropic).
The author is responsible for the correspondence between the formal statements and the
results of the paper.

## License

Apache License 2.0. See `LICENSE`.
# fictitious-play-nonconvergence-lean
