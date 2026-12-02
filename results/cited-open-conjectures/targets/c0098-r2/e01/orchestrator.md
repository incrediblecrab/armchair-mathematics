{
  "action": "extremes",
  "reason": "There is an exact benchmark just one direction above the conjectured minimum. For p=3m+1 prime, let H have order m in F_p^* and take the origin plus H on each of the three coordinate axes. This set spans F_p^3 and determines exactly 3+3m=p+2 directions: the three axes and m coordinate-ratio directions for each pair of axes.",
  "hypothesis": {
    "idea": "Test unions of scalar-subgroup orbits on more than three rays, prioritizing configurations where several rays lie in a common plane. Different ray pairs can then contribute overlapping sets of directions.",
    "why": "Merely changing the occupancies on three independent rays cannot beat the benchmark. With the origin included and nonzero coordinate sets A, B, C, the exact count is 3+|A/B|+|B/C|+|C/A|, at least 3+|A|+|B|+|C|=p+2. More rays allow coincidences excluded by this formula.",
    "compute": "For small primes p and divisors h of p-1, place one orbit of the order-h scalar subgroup on each of (p-1)/h distinct rays, together with the origin. Fix three independent orbit representatives to the coordinate vectors by a linear change of basis. Enumerate the remaining rays and cosets, pruning whenever partial sets already exceed p directions. For any survivor, output the points and the complete set of pair differences normalized by their first nonzero coordinate."
  }
}
