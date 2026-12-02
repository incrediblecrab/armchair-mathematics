{
  "action": "deepen",
  "reason": "The untested a=3 ranks admit an exact reduction: one KOH summand covers the entire upper tail, and the deficit at every other rank is at most m, independent of the longer degree parameter.",
  "hypothesis": {
    "idea": "Orient the rectangle as G(3m,c), since 3 divides bc, and put d=mc. For c>=5, test whether the KOH summands indexed by partitions with largest part at most 3 already dominate the gains of G(3,d).",
    "why": "The partition (3^m) contributes q^(6m)G(3,d-4m). Through the midpoint, the gain still needed after this term is exactly R(k)=#{0<=j<m : 6j<=k<=d+2j and k!=6j+1}. This follows by telescoping: the first difference of G(3,t)-q^6 G(3,t-4) is 1 on ranks 0 through t except rank 1, and zero thereafter through the midpoint. In particular R(k)=0 for k>d+2m-2.",
    "compute": "Verify the interval identity from the Gaussian product, then sum the gains of the remaining partitions (3^i,2^j,1^l) with 3i+2j+l=3m on c<k<=min(floor(3d/2),d+2m-2). Seek an interval bound covering R(k), including equality cases. If this restricted sum falls short, compute adjacent coefficients of both full Gaussians at that rank; only a negative full margin is a counterexample."
  }
}
