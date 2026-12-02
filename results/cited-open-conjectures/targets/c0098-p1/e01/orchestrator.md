{
  "action": "team",
  "reason": "Three independent tests have concrete starting points: an exhaustive small-prime search, a family only two directions above the counterexample cutoff, and a linear constraint on any counterexample.",
  "hypothesis": {
    "idea": "Test small primes, multiplicative-subgroup configurations, and lifts of planar graphs in parallel.",
    "why": "For p ≡ 1 mod 3, let H have order (p−1)/3. The set {0} ∪ H e₁ ∪ H e₂ ∪ H e₃ has exactly p+2 directions: three axes and |H| directions [eᵢ−h eⱼ] for each i<j. This gives a near miss, not a counterexample. Independently, any set with at most p directions can be written as (x,f(x),g(x)): at most p points in the projective plane of directions miss some projective line, so a linear coordinate with that kernel separates all p points.",
    "compute": "1. Exhaust p=7 first, then p=11 as feasible: fix the affine frame 0,e₁,e₂,e₃ and prune partial sets once they exceed p directions. 2. Test unions of subgroup orbits on four or more rays, prioritizing configurations where directions from different ray pairs can coincide. 3. For each planar graph f with d slopes, at least 2d−p slope classes must remain unsplit in any lift with at most p directions. For an unsplit class s, impose g(y)−g(x)=c_s(y−x) on every chord of slope s and solve over F_p. Discard lifts in span{1,x,f}. Certify any survivor by listing its points, a nonzero affine-frame determinant, and its distinct differences normalized to first nonzero coordinate 1."
  }
}
