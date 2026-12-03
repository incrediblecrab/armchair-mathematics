```lean
open scoped BigOperators
open MeasureTheory

-- The jumps of (n mod k)/k are 1/k minus the indicator of residue 0.
-- Look for the periodic-series continuation and partial-sum integral separately.
set_option maxHeartbeats 1500000 in
#find ZMod.LFunction _ _ = _
set_option maxHeartbeats 1500000 in
#find LSeriesHasSum _ _ (ZMod.LFunction _ _)
set_option maxHeartbeats 1500000 in
#find LSeries _ _ = ZMod.LFunction _ _
set_option maxHeartbeats 1500000 in
#find LSeries _ _ = _ * _
#find HurwitzZeta.hurwitzZeta 0 _ = _
#find ZMod.LFunction (fun _ => _) _ = _
#check ZMod.LFunction_def
#check LSeries_eq_mul_integral
#check LSeries_eq_mul_integral'
#check ZMod.LFunction_eq_LSeries
#check ZMod.LFunction_eq_LSeries_of_sum_zero
#check HurwitzZeta.hurwitzZeta_zero
```
