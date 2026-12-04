{
  "action": "team",
  "direction": null,
  "reason": "The sixfold admits explicit relative plane charts away from the origin of its four-dimensional base. This gives a concrete gluing problem for the positive direction and singles out one plane to test for an absolute obstruction in the negative direction.",
  "hypothesis": {
    "idea": "Run three attacks: certify the punctured-base charts in Lean; try to glue them to six polynomial coordinates; independently test whether every locally nilpotent derivation preserves the ideal J=(x,y,z,h,T) of the exceptional plane.",
    "why": "A single relative trivialization over the punctured base would extend across the missing plane by normality and codimension four, proving this candidate polynomial. Conversely, invariance of J under every locally nilpotent derivation would rule out affine six-space: translations preserve no nonempty proper closed subset. Failure of relative gluing alone is not a counterexample.",
    "compute": "Put c=yh−z². Use r²=xb−z²a on D(x) and D(z), and h²a=zb−c², hr=b+zc on D(h). After shears, one coefficient is r² or c² and the parameter polynomial is T+uT² with u² divisible by that coefficient, so T−uT² is its inverse modulo the coefficient. D(a) is immediate; these four opens cover the punctured base. Compute the chart transitions explicitly. For the independent J test, seek a derivation nonzero in a normal direction modulo J; preservation by the six known fields does not suffice."
  }
}
