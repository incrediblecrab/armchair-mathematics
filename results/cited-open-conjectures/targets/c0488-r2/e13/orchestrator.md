{
  "action": "deepen",
  "reason": "The unique irreducible cubic case has a forced factorization not used in the length-91 residual test: the Artinian quartic ideal contains a product of two singular quadrics. Choosing that product as a linking equation makes the same factorization available on both sides of the link.",
  "hypothesis": {
    "idea": "At (d,m,r)=(4,4,20), splitting the point quotient and its residual along the two quadrics rules out 101 points when the unique Artinian cubic F is irreducible.",
    "why": "Write J for the Artinian ideal in four variables. Since H_T(3)=34 and H_T(4)≤50, h_T(4)≤16, so P(J₄) has dimension at least 18 in P³⁴. Products Q₁Q₂ of two singular quadrics form a closed locus of dimension 16: each factor ranges over a dimension-8 hypersurface in P⁹ and factorization has finite fibers. The loci therefore meet. Since F is irreducible, F and Q₁Q₂ are coprime and extend to a (3,4,4,4) link using two quartics from J.",
    "compute": "Enumerate trace and colon profiles in both factor orders for J and its residual K. Impose h_T=h_{S/(J+(Q₁))}+z²h_{S/(J:Q₁)} and the analogous identities. Pair J+(Q₁) with K:Q₂ by reflection in the (2,3,4,4) CI of socle degree 9, and interchange the factors. Test length 101, H_T(4)≤50 and h_K(7)≥12, allowing repeated factors. If profiles survive, take a plane through a singular point of each quadric: both restrictions split into linear factors or vanish, giving simultaneous plane-trace constraints. Report surviving profiles as numerical possibilities, not counterexamples."
  }
}
