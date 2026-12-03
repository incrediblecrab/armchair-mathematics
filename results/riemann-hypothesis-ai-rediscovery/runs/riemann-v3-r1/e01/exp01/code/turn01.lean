import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


#check riemannZeta_one_sub
#check completedRiemannZeta_one_sub
#check riemannZeta_def
#check riemannZeta_zero
#check riemannZeta_neg_nat_eq_zero
#check riemannZeta_ne_zero_of_one_le_re
#check Complex.Gammaℝ
#check Complex.Gammaℝ_ne_zero

example : P := by
  unfold P RiemannHypothesis
  trace_state
  sorry



end Problem
