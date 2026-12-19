[
  {
    "idea": "Test whether one large maximal-label block breaks real-rootedness for either (1,2,r) or (2,1,r), with 2 ≤ r ≤ 40.",
    "why": "The two three-node multisets give a controlled comparison: their parity enumerators are yz(3x²+y²+z²) and yz(4x²+y²+z²), respectively. Thus the same forest insertion acts on two attainable mixtures differing in just one coefficient.",
    "compute": "Let F = Σ x^ee y^oe z^(number of odd-outdegree nodes), starting from F=x for the lone root. A block acts by B_r F = [u^r]F(X,Y,Z), where X=x+uYZ, Y=y+uXZ, Z=z+uXY. These equations follow by peeling the rightmost new child: its subtree starts at the opposite level and its removal toggles the parent's degree parity. For an odd-degree parent either level gives the same product XY. Expand once through u^40 for each seed. Send each monomial x^a y^b z^c to row floor(a/2), exponent floor(b/2).",
    "progress_signal": "For every nonconstant row P, compute H=P/gcd(P,P') and its Sturm count on the real line. A count below deg H certifies failure; record the composition, row index, coefficients, and endpoint sign variations. A repeated real root alone does not count."
  },
  {
    "idea": "Test whether identifying two separated pairs of consecutive labels causes a failure that neither identification causes alone.",
    "why": "This probes a sparse perturbation of the all-distinct case rather than a large block. A doubleton is not two singleton insertions divided by two: attachments at the same old vertex receive a correction. The intervening singletons can change which parity classes receive the second correction.",
    "compute": "Search compositions (1^a,2,1^b,2,1^c), where 1^a denotes a run of singleton parts, a ≥ 2, b ≥ 1, c ≥ 0, and a+b+c ≤ 18. Use D=yz∂x+xz∂y+xy∂z for a singleton. For a doubleton use 2B₂=D²+x(y²+z²)∂x+y(x²+z²)∂y+z(x²+y²)∂z, obtained by expanding the block equations through u². Cache common prefixes and Sturm-test the extracted rows.",
    "progress_signal": "For a failing row, split each doubleton separately into two singleton parts and test the same row index. A certified nonreal pair in the original row with full real-root counts in both controls isolates the two-identification mechanism."
  },
  {
    "idea": "Search for a collision of two reciprocal root pairs in the near-maximal-ee row i=floor(N/2)−4 of compositions formed by repeating (2,3) or (3,2) exactly k times, 2 ≤ k ≤ 120.",
    "why": "This tests strong conditioning at sizes inaccessible to full tree enumeration. The block equations preserve y,z symmetry. Also ee ≡ N+1 and oe ≡ N modulo 2, by summing outdegrees over each level parity. Together these make the selected row a palindromic quartic whenever its endpoint coefficient is nonzero.",
    "compute": "During block insertion discard monomials of total y,z degree above 10: neither Y nor Z has a term of y,z degree zero, so that degree cannot decrease, and the target row has y,z degree 8 for even N or 10 for odd N. Write the row as A+Bt+Ct²+Bt³+At⁴. For A>0, division by t² gives A s²+B s+C−2A with s=t+1/t; all four zeros are real exactly when both s-roots are real and at most −2.",
    "progress_signal": "Any one of B²−4A(C−2A)<0, B<4A, or C−2B+2A<0 is an exact certificate when A>0. Record the motif, k, i, and (A,B,C). If A=0, test the actual lower-degree polynomial instead."
  }
]
