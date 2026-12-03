```lean
-- Look for a Mathlib formula in the critical strip from which to prove
-- the zero-moment identity, rather than assuming it for the fitted columns.
#find riemannZeta _ = _
#find _ = riemannZeta _
#find HasSum _ (riemannZeta _)
#find Filter.Tendsto _ _ (nhds (riemannZeta _))
#find _ * riemannZeta _ = _
#find _ = _ * riemannZeta _
#check LSeries
#check LSeriesHasSum
#check HurwitzZeta.hurwitzZeta
#check ZMod.LFunction
#check Complex.cpow_neg
#check Complex.hasDerivAt_ofReal_cpow_const
```
