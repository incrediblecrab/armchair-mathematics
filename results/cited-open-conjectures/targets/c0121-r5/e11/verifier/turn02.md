VERDICT:
{
  "refutes": true,
  "reason": "The same type A9 cluster monomial is log-concave in the comparison seed but not in the test seed. This refutes Conjecture 1.1(2) for log-concavity. Both expansions are unimodal, so this example does not refute seed independence of unimodality.",
  "certificate": "Both listed seeds have nine distinct pairwise noncrossing diagonals of the 12-gon. In the comparison seed, M = p_{0,5}^14 p_{1,4} p_{5,7}^2 p_{7,9} has a single term, with exponent vector (14,1,2,1,0,0,0,0,0) and coefficient 1. Reconstructing the four factors by Ptolemy and multiplying with all nine test variables retained gives the complete slice at (7,-8,6,q,-1,0,-1,-1,6): its coefficients are 102960, 25740, 6864 at q = -8, -7, -6 respectively, and zero elsewhere. At q = -7, the log-concavity difference is 25740^2 - 102960*6864 = -44169840 < 0."
}
