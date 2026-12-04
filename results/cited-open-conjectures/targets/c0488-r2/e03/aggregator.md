[
  {
    "idea": "Test three Frobenius-conjugate 13-point orbits once for both (3,4,11) and (3,4,10).",
    "why": "One inexpensive cubic-rank computation tests two thresholds. The 39 orbit points already beat 37 at r=11; at r=10 they equal 39, so an extra point is essential. The log favors equality and reports no counterexample.",
    "compute": "Over F27 fix ζ of order 13. Use weights A=(0,1,a,b,c), starting with permutations of (0,1,3,9,a). For p=(1,ζ^i,ζ^j,ζ^k,ζ^l), take the diagonal A-orbits of p, p³ and p⁹, retaining three distinct cosets. Group cubic monomials x^u by A·u mod 13. The cubic rank c is the sum of the F3-span dimensions of the p^u in each group. Compute the full kernel only for c≤25.",
    "progress_signal": "Certify that the saturated cubic kernel has zero-dimensional projective base. If c≤24, retain four cuts with finite intersection and extend to 11 kernel cubics: the 39 listed points suffice. If c=25, test coordinate vertices first, then the radical of the kernel; require at least 40 distinct zeros for r=10."
  },
  {
    "idea": "Screen a 42-point cyclic orbit plus one vertex as a residual at (4,4,20).",
    "why": "A modular sumset rejects candidates before any polynomial-system computation. Unlike the logged single-orbit search, this tests quintic rank on the residual, not cubic rank on the proposed counterexample.",
    "compute": "Over Q(ζ₄₂), take A=(0,1,a,b,c), 1<a<b<c<42, and Y={[t^A]: t^42=1}∪{e_j}. Compute h=|5A mod 42|+δ_j, where δ_j=1 exactly when a quintic monomial other than x_j^5 has weight 5A_j. For h≤35, seek two cubics and two quartics through Y cutting a reduced zero-dimensional intersection X of degree 144.",
    "progress_signal": "Record A, j and the four cuts. The complement has 101 distinct points, and linkage gives dim I(X minus Y)_4=12+43−h≥20. Retaining the two quartics and the linear multiples of both cubics guarantees finite base, beating H′₁₇=100."
  },
  {
    "idea": "Search symmetry-reduced quintic links on the F4 Hermitian cubic surface, starting with 33-point residuals.",
    "why": "Five points on a line force a quartic component, which helps lower the measured rank without forcing a component in the quintics used for the finite cut. The first search uses only nine fixed points and twelve triples.",
    "compute": "On S: Σx_i³=0, enumerate 33-point unions of orbits of x₀↦ωx₀, with ω of order three. Compute the quartic evaluation rank h over F4 and retain h≤21. For a survivor, find two explicit quintics through Y such that X=V(S,F,G) is zero-dimensional of degree 75 with empty projective Jacobian rank-drop locus. For other subset sizes n, use r=12+n−h and filter by 75−n>H′_{r−2}(5,3) before seeking cuts.",
    "progress_signal": "At n=33, a certified reduced cut gives 42 distinct residual points on at least 24 quintics, versus H′₂₂=41. Keep F, G and the quadratic multiples of S in the chosen space. Neither a quartic-rank hit nor degree 75 counted with multiplicity suffices."
  },
  {
    "idea": "Merge the order-17 and order-7 coset searches into one residual-rank test at (3,4,9).",
    "why": "All three variants seek the same five missing quartic conditions inside an 81-point cubic intersection. The order-17 pair with and without a vertex can be tested from the same blocks; the five-orbit characteristic-two variant is a distinct second pass.",
    "compute": "First use A=(0,1,a,b,c) with 1<a<b<c<17 over Q(ζ₁₇). Take two A-orbits with centers 1 and (1,1,ζ^i,ζ^j,ζ^k), (i,j,k)≠0 mod 17. Test their 34-point union, then append each coordinate vertex. Second, over F64 use weights (0,1,a,b,c) with 1<a<b<c<7 and five order-seven orbits with distinct centers in (μ₃)^4, one normalized to 1. Sum the quartic evaluation ranks in the character blocks, including the vertex row when present.",
    "progress_signal": "For n=34 require h≤29; for n=35 require h≤30. Exhibit four kernel cubics cutting 81 distinct points. Linkage then gives 4+n−h≥9 cubics through the 47- or 46-point complement. Retain the four cuts when selecting nine cubics; either count beats H′₆=45."
  },
  {
    "idea": "Test 22-point, cubic-rank-14 residuals at (4,3,14), prioritizing hosts whose 48 points can be certified once.",
    "why": "The line-packet proposals have the same target and linkage certificate. Four points on a line constrain a cubic as much as the entire line, while a quartic can still cut it in four distinct points.",
    "compute": "Over the algebraic numbers take S=Σx_i³, G=x₀⁴+2x₁⁴+4x₂⁴+kx₃⁴ for k=8,…,15, and either D=(x₀³+x₁³)(x₀+x₂) or D=Q₁Q_ω with Q_a=x₀x₃−a x₁x₂ and ω a primitive cube root. Verify X=V(S,D,G) is reduced of degree 48. Start with four whole four-point line packets; adjoin cubic evaluation rows and include all rows already in their span, pruning above rank 14. In the F4 Hermitian variant, search 22-point sets with the same rank cap, reject five collinear points, and require two explicit quartics giving a reduced degree-48 cut with S.",
    "progress_signal": "A rank-at-most-14 span containing 22 points in a certified host gives a 26-point complement. Its quartic kernel has dimension 6+22−H_Y(3)≥14; retaining the two quartic cuts and the four x_iS gives finite base. The prediction is H′₁₂=25."
  },
  {
    "idea": "Search order-five invariant cubic intersections at (3,4,9) after the cheaper character screens.",
    "why": "This reverses the expensive step: certify one host first, then test all 11,440 choices of seven free orbits by small rank calculations. No separate base-locus computation is needed for each choice.",
    "compute": "Over the algebraic closure of F16, with indices mod 5 and λ_w∈F16*, set F_w=Σ_i x_i²x_{w−2i}+(λ_w−1)x_{2w}³ for w=1,…,4. Keep only reduced zero-dimensional degree-81 intersections. Under x_i↦ζ^i x_i for ζ of order five, remove the unique fixed point and group the remaining points into 16 free orbits. For each seven-orbit union Y, sum the ranks of the five quartic weight blocks evaluated on its representatives.",
    "progress_signal": "A block-rank sum h≤30, together with the explicit parameters and orbit representatives, gives 46 distinct complementary points on 4+35−h≥9 cubics. Keeping the four F_w certifies finiteness, so 46 beats 45."
  }
]
