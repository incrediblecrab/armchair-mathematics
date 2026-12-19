{
  "action": "deepen",
  "reason": "The 17 conjugates with C(2)=5 admit a decisive all-stretch test. The LR stretching polynomial has degree exactly d=dim P. If d≤2, the counts 1,3,5 at M=0,1,2 force C(M)=2M+1. If d≥3, some M between 3 and d must disagree with that line, and C(2)=5 already excludes the quadratic branch.",
  "hypothesis": {
    "idea": "A conjugate with C(2)=5 may have three collinear integral hives but a higher-dimensional rational hive polytope.",
    "why": "Agreement at M=3 would leave later stretches unresolved; exact affine dimension either closes the case or bounds the search for a counterexample.",
    "compute": "Recover the 17 triples and compute a rational relative-interior hive for each. With boundary entries fixed, d is the number of interior coordinates minus the rank of the rhombus rows tight there. For any d≥3, enumerate exact LR counts at M=3 through d until the first mismatch; retain the triple, its exhaustive base tableaux, and both distinguishing stretch counts. If all 17 close, apply the same dimension test to the C(2)=6 conjugates, where 1,3,6 force the binomial branch whenever d≤2."
  }
}
