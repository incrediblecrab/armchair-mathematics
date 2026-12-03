{
  "action": "team",
  "reason": "An excess needs only one intersection number; a deficit needs an exhaustive genus computation. Test both while independently checking which direction is already ruled out by known bounds.",
  "hypothesis": {
    "idea": "Test for a deficit where the prediction jumps, especially at g=(p−1)/2; test for an excess where an extra factor of p could enter from permuting p equal genus-(p−1)/2 components, first at (g,p)=(10,5).",
    "why": "The prediction at (10,5) is 5, so a single reduced denominator divisible by 5^6 would refute it. The component symmetry motivates this test but is not itself a certificate.",
    "compute": "In parallel: (1) compute exact D_g for 2≤g≤10 by memoized DVV recursion over every partition of 3g−3 into parts a_i−1, which exhausts the top-degree monomials; (2) independently test repeated-exponent correlators at (10,5) and (21,7), starting with all a_i=2, retaining the exact reduced fraction for any excess; (3) check the source paper and subsequent results for proved upper or lower bounds applying to this precise D_g."
  }
}
