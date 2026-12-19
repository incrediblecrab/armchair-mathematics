{
  "action": "team",
  "reason": "There is an exact family only two directions above the cutoff. Test its symmetry, test lifts of planar sets with few slopes, and independently search small primes without structural assumptions.",
  "hypothesis": {
    "idea": "For p ≡ 1 mod 3, let H be the cubes in F_p^* and take 0 together with H e_i on each of the three coordinate axes. This nonplanar p-point set determines exactly p+2 directions: three axes and |H| cross-axis ratios for each of the three axis pairs.",
    "why": "The three ratio sets occupy disjoint parts of the projective plane. Configurations on more rays can have coincidences between directions from disjoint ray pairs. A complementary search can measure the same potential savings by counting how many times each planar slope splits under a lift.",
    "compute": "In parallel: (1) enumerate unions of scalar-subgroup orbits on rays, prioritizing coincidences between disjoint ray pairs; (2) for the planar graph f(t)=t^((p+1)/2), search nonaffine lifts g with total cost at most p, where the cost is the sum over planar slopes m of the number of distinct g-slopes among pairs of f-slope m, excluding g in span{1,t,f}; (3) search p=7,11,13 in order by fixing 0,e1,e2,e3 and pruning a partial set as soon as it exceeds p directions. Certify any hit by listing its points, a nonzero affine determinant, and all pair differences normalized to first nonzero coordinate 1 with duplicates removed."
  }
}
