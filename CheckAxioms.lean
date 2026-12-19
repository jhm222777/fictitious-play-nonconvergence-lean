import ZeroSumFP

-- Run with `lake env lean CheckAxioms.lean`. Each theorem should depend only on
-- `propext`, `Classical.choice` and `Quot.sound`.
#print axioms ZeroSumFP.not_tendsto_of_assumptions
#print axioms ZeroSumFP.not_tendsto_no_prior
#print axioms ZeroSumFP.counterexample_n_one
#print axioms ZeroSumFP.nonvacuous
