[
  {
    "idea": "Look for a support gap across the diagonal 05 in the type A7 decagon seed T=(02,24,04,05,57,79,59), writing ab for the diagonal (a,b). Start with M=p19 p28 p37 p46.",
    "why": "The grading deg(p_ab)=((-1)^a+(-1)^b)/2 makes Ptolemy homogeneous and gives every boundary edge degree zero. Of the seven seed variables, only p05 has degree zero, so it is the only direction that can have a nonsingleton slice. Each proposed factor crosses 05, coupling choices from the two hexagons on its sides.",
    "compute": "Precompute the Laurent supports of the 16 diagonals joining {1,2,3,4} to {6,7,8,9} by Ptolemy with boundary edges set to 1. Test every pairwise noncrossing multiset of at most four such diagonals. Positivity makes the product support exactly the set of sums of factor exponents. Group by the six exponents off 05 and inspect consecutive occupied indices.",
    "progress_signal": "A jump from q to r>q+1 certifies failure of unimodality. Recompute the two endpoint coefficients as integers and report them, the intervening zero, the six fixed exponents, and M. If r=q+2, the same gap also violates log-concavity. In any triangulation containing its factors, that same M is a single monomial."
  },
  {
    "idea": "Look for a log-concavity failure with three strictly positive coefficients in the type A6 nonagon seed T=(03,36,06,02,35,68). Use the three sides of a second triangle as factors: M=p_ij^r p_jk^s p_ik^t, with i in {1,2}, j in {4,5}, and k in {7,8}.",
    "why": "Each target side crosses a different pair of sides of the central seed triangle 036. The three pairs overlap cyclically rather than being nested or disjoint. This tests whether different factorizations of a Laurent term can inflate both neighboring coefficients relative to a positive middle coefficient, even when there is no support gap.",
    "compute": "For the eight target triangles, cache the three Ptolemy expansions as integer coefficient maps. Convolve for r,s,t>=1 with r+s+t<=7. In all six coordinate directions, minimize the exact ratio B^2/(AC) over strictly positive consecutive slice triples (A,B,C).",
    "progress_signal": "A ratio below 1 gives a certificate consisting of (i,j,k,r,s,t), the direction, the fixed exponents, the middle index, and the three integers A,B,C. It disproves seed independence of log-concavity by comparison with a triangulation containing the target triangle; it need not disprove unimodality."
  },
  {
    "idea": "Test arbitrarily high multiplicities near a support vertex in the alternating type A4 heptagon seed (a,b,c,d)=(p02,p26,p36,p35). Take M=(p15^r p24)^m p14 for r in {1,2,3} and m>=1; the three diagonals are compatible.",
    "why": "Near a vertex, only a bounded number of copies can contribute a nonconstant numerator term. The three coefficients in a log-concavity inequality are therefore polynomials in m at fixed offsets. Their determinant can be tested for a late sign change without expanding a large power.",
    "compute": "Ptolemy gives p15=P/(abc), p24=Q/(cd), p14=R/(abcd), where P=ac+(1+b)(1+bd), Q=1+c+bd, and R=ac(1+c)+(1+b)(1+c+bd). Put F=P^r Q. For every nonnegative u of total degree at most 10, compute C_u(m)=sum_{h=0}^{10} binom(m,h)[x^u](F-1)^h R. This is exact since F has constant term 1. For triples inside the cutoff, isolate the real roots of each nonzero polynomial D(m)=C_u(m)^2-C_{u-e_j}(m)C_{u+e_j}(m) and test for an integer m>=1 in a negative interval.",
    "progress_signal": "A hit yields an explicit r,m and three exact integer coefficients, with middle Laurent exponent u-(rm+1,rm+1,(r+1)m+1,m+1). The containing cluster supplies the good seed. A clean run rules out every multiplicity m for the tested offsets, not just powers small enough to expand."
  }
]
