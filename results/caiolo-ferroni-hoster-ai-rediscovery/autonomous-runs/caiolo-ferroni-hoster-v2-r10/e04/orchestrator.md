{
  "action": "deepen",
  "reason": "Binary complementary deletion has an exact flag-count correction: each exceptional split plane contains just one surviving point. This makes the previously uncovered family testable at rank nine and above, not just ranks six and seven.",
  "hypothesis": {
    "idea": "Test rank-r truncations of the binary vector matroid on the points (u,v) with both coordinates nonzero, where the coordinate spaces have dimensions a and b. Include highly unequal dimensions and the untruncated case r=a+b.",
    "why": "Apart from spaces contained in a coordinate summand, the only nonzero spaces not spanned by their surviving points are sums of two coordinate lines. Indeed, if a space W is larger than (W∩U)+(W∩V), each nonzero coset of that sum consists entirely of surviving points, and together they span W. In the split case with both intersections nonzero, differences of surviving points span either coordinate intersection of dimension at least two, after which the other is recovered.",
    "compute": "Put n=a+b and let C_m(R) count flags at ranks R in a binary m-space, with C_m(∅)=1. For nonempty T⊆[r−1], k=min T, the exact flag count is ([n choose k]_2−[a choose k]_2−[b choose k]_2) C_{n−k}({t−k:t∈T,t>k}) minus, if 2∈T, (2^a−1)(2^b−1) C_{n−2}({t−2:t∈T,t>2}). The subtraction works whether or not 1∈T: if a point is required below a split plane, exactly one survives. Set f(∅)=1 and apply the logged gamma transform. Screen r=5 through 13 by exact Hermite tests, including a=1,2 and b≫a. For any negative principal minor, report (a,b,r), G and the indexed minor, then independently recover H* by kernel inversion with top rank r."
  }
}
