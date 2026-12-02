[
  {
    "idea": "Test 4,096 rank-5 binary restrictions with a full Fano plane meeting a three-point plane at one point. In F₂⁵, retain every nonzero vector of P=span(e1,e2,e3), retain e4 and e5, and add any subset of the 12 vectors with x1=1 and (x4,x5)≠(0,0).",
    "why": "The restriction to span(e3,e4,e5) stays fixed at {e3,e4,e5}. The 12 switches change incidences between the two planes, not their sizes. This directly tests whether lines can acquire enough containing hyperplanes to raise B faster than A²/m, without the symmetry of full projective geometry.",
    "compute": "Precompute the 374 subspaces U of F₂⁵. For each point mask S, keep U exactly when S∩U spans U; inclusion then gives the flat order. Two Möbius passes give m and W_i. Compute A=W₁+W₂+W₃−3m and B=f₂₄−f₂−f₄+1.",
    "progress_signal": "Report the maximum exact ratio 4mB/A² and its 12-bit mask. A value above 1 gives a negative quadratic discriminant; verify that mask’s H* by the interval recurrence. A maximum at most 1 excludes the entire search."
  },
  {
    "idea": "Test rank-7 two-sums with a Vámos factor, varying which four-element circuits meet the gluing point. Use four pairs numbered 0–3 in each factor. On the left, all four-subsets are bases except unions of two pairs other than the union 2∪3. On the right, exclude the pair-unions indexed by the edges of any graph J on {0,1,2,3}. Glue an element of right pair 0 to an element of left pair 0 or 2, then take the two-sum.",
    "why": "Circuits through the gluing point combine across the two factors; circuits avoiding it survive unchanged. Thus graphs with the same edge count but different incidence at pair 0 test a distinction that the spike’s single tightening parameter cannot capture.",
    "compute": "There are only 20 right graphs up to permutations fixing 0, hence at most 40 cases. Tabulate ranks on the 2¹⁴ subsets: add the two factor ranks and subtract 1 exactly when both parts span the gluing point. Extract flats, count flags by rank set, and form the cubic G by Theorem 4.9.",
    "progress_signal": "Compare exact cubic discriminants for equal-edge-count graphs with different degrees at 0. A negative discriminant is decisive: retain J and the left gluing pair, and independently reconstruct H* from interval Möbius values."
  },
  {
    "idea": "Test rank-9 transversal matroids with five overlapping neighborhoods of matching slots: {1,2,3}, {3,4,5}, {5,6,7}, {7,8,9}, {9,1}. Give each neighborhood N_j either |N_j| or L elements, independently, for L=8,32,128. Independence means matchability into distinct slots.",
    "why": "Making two adjacent blocks large stresses a shared slot; making separated blocks large does not. Comparing those choices at the same rank and block sizes tests whether their different flag counts can destroy real-rootedness of the quartic G.",
    "compute": "Use flat orbits indexed by block counts k. A flat either contains the whole block or has k_j<|N_j|, so there are at most 4⁴·3=768 states even at L=128. Compute rank by maximum matching and test flatness by adding one element of each nonfull block. Inside a flat of type v, the number of subflats of type u≤v is ∏ binom(v_j,u_j). Use these weights in Propositions 4.6–4.7 to compute H* and extract G for all 96 parameter choices.",
    "progress_signal": "For G=Σg_i t^i of degree four, 4g₂²<9g₁g₃ is already an exact Newton-inequality certificate. Whether or not it fires, use Sturm on D=G/gcd(G,G′): fewer than deg(D) negative roots certifies failure, including cases a quartic discriminant sign alone would miss."
  }
]
