{
  "action": "deepen",
  "reason": "A dimension count on completely split cubics could settle the entire (3,4,11) case, including nonreduced residuals. It also applies to the length-14 obstruction at (3,4,10), without another search over jets.",
  "hypothesis": {
    "idea": "Prove a reusable criterion: if T has finite cubic base in P⁴ and h_T(3)≤9, its Hilbert function after Artinian reduction is realized by a monomial ideal containing the four pure cubes.",
    "why": "After reduction, the cubic kernel has dimension at least 20−9=11. Its projectivization therefore meets the 9-dimensional variety of products of three linear forms in P¹⁹. Since the cubic kernel is basepoint-free, that product extends to a regular sequence of four cubics in the kernel. This is precisely where a split-factor EGH lifting argument could replace the four-variable multiplication estimates.",
    "compute": "Verify the split-factor lifting lemma, including repeated factors and arbitrary characteristic. For its ternary (3,3,3) input, check that the recorded b₃(k) bounds give the pure-cube shadow bound in degree 2→3; socle-six linkage gives the complementary degree pairs. Then test a hypothetical 38-point Z with H_Z(3)≤24. Without a quadric, H_Z(2)=15, so h_Z(3)≤9. With a quadric, a (2,3,3,3) link gives length-16 T with H_T(3)≤13, which also forces h_T(3)≤9 by Macaulay growth. Verify by Clements–Lindström compression in {0,1,2}⁴ that order ideals of sizes 38 and 16 contain at least 25 and 14 monomials of degree ≤3, respectively. These give contradictions in both branches. The same calculation at size 14 gives 13, against the residual budget of 12 at (3,4,10)."
  }
}
