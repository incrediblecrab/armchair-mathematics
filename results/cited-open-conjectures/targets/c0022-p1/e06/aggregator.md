[
  {
    "idea": "Change the adjacency of the Golay square. On the square of the 4,096-vertex Golay graph, test all 7,175 unions of one to three nonidentity unordered coordinate-distance types, skipping known failures.",
    "why": "This is the cheapest search directly motivated by an observed interior reversal. Only 36 profile states are needed. Changing edges changes both distances and cosines: the Cartesian reversal is not a certificate, and the realized evidence still favors the endpoint conjecture.",
    "compute": "For each type (a,b), sum the distinct tensor orders of A_a⊗A_b. Multiply these matrices using the Golay intersection array. For each adjacency union, BFS on multiplication support and require connectivity and constant neighbor totals into each shell from every profile in a given shell. For a survivor, compute θ₁ and its cosines from the shell matrix; all comparisons here are rational.",
    "progress_signal": "A new distance-regular array with d≥5 passes the first gate. A counterexample requires the same d/2<i≤d−2 to give Δ(i,e)=i²(1−u_e)−e²(1−u_i)>0 for both e=d−1 and e=d. Use this test for every search below; a tie fails."
  },
  {
    "idea": "Merge the signed Lagrangian searches into one orbital computation on Sp(2m,5)/P⁺, where P⁺ stabilizes a Lagrangian with square determinant on it.",
    "why": "The graphs are realized before any spectral calculation, yet only 2(m+1) pair types are needed. Rank-two moves change the projected adjacency, so the obstruction to an antipodal diameter-(2m+1) lift of ordinary dual-polar adjacency does not exclude them.",
    "compute": "Index types by intersection codimension and determinant sign. Compute their integer products by signed distance-one recurrence or double-coset multiplication. Test all nonempty unions at m=4,5,6 (511, 2,047, 8,191), and all 1,159 unions of at most three types at m=9. Prioritize the m=9 signed rank-two relations, alone or with a signed rank-one relation: opposite base Lagrangians then require at least five steps.",
    "progress_signal": "Require connectivity and shell-constant neighbor totals on the orbital states. Discard arrays already excluded in the log. For a new survivor, isolate the second-largest shell-matrix root and certify both Δ signs in its real algebraic number field."
  },
  {
    "idea": "Enumerate the 11,011 codimension-two subcodes C of the perfect ternary [11,6,5] Golay code Q and test the ±unit-step graphs on F₃¹¹/C.",
    "why": "Each graph has only 2,187 vertices. It is a nine-sheeted cover with coordinate triangles, not a binary parity lift, and no antipodal assumption is needed.",
    "compute": "Take Q with cyclic zeros indexed by {1,3,4,5,9} modulo 11. Let Y be the minimum-nonzero-weight words in C⊥. Reject if Y does not span C⊥: the θ₁ projector then identifies distinct cosets. BFS from zero suffices for the three neighbor-count tests. For a survivor put N_i=|{y∈Y:y·x=0}| at a shell-i representative; pairing y with −y gives u_i=(3N_i−|Y|)/(2|Y|).",
    "progress_signal": "A certificate consists of a generator matrix for C, its verified array, and one eligible i with i²(|Y|−N_e)>e²(|Y|−N_i) at both endpoints. No root isolation is necessary."
  },
  {
    "idea": "Test the three Lee lifts of the Golay generators, using signed octads before BFS.",
    "why": "A single signed relation can reject a 4¹²-vertex candidate. These lifts retain the Golay graph modulo two but are not its Cartesian powers or its two-sheeted covers.",
    "compute": "In F=F₂[α]/(α¹¹+α²+1), put H=⟨α⁸⁹⟩ and let B read polynomial-basis digits modulo four. Use ±s_h on (Z/4)¹² with s_h=(1,B(h)+2B(γh⁵)), for γ=0,1,α. Enumerate the signings of each weight-eight relation among the reduced columns. A vanishing signed octad gives a depth-four vertex with at least eight backward neighbors, whereas 2s_a+2s_b, a≠b, has exactly four.",
    "progress_signal": "A signed octad is an exact rejection. Only if none exists, verify every shell about zero and compute the second-largest character eigenvalue and both Δ signs."
  },
  {
    "idea": "Test the nonabelian Golay voltage lift and its central-line quotients, reducing equivalent lines first.",
    "why": "This changes the commutation of shortest paths without prescribing a lift diameter. The full graph is larger than the preceding candidates, but field symmetries reduce 2,047 nonzero line parameters to nine orbits.",
    "compute": "With F and H as in the Lee search, use steps (h,1,0) on F×F₂×F with product (x,p,z)(y,q,w)=(x+y,p+q,z+w+xy²+py²⁵⁶). Test the full group and quotients by ⟨(0,0,λ)⟩. Scaling by t∈H sends λ to t³λ, and Frobenius sends λ to λ². Reject any line killing a commutator (h+g)³: some distinct step pairs then commute and others do not, giving unequal backward counts at depth two.",
    "progress_signal": "For the remaining representatives, BFS from the identity until the first unequal shell counts or a complete array. Only a complete array followed by two strict Δ signs certifies a witness."
  },
  {
    "idea": "Screen Hermitian rank-metric quotients by counting minimum-rank codewords before constructing shells.",
    "why": "The rank-seven count gives a necessary integer test on two explicit codes. It is much cheaper than enumerating either quotient, and the failed multiplication-only control does not decide the enlarged codes.",
    "compute": "On F=GF(4⁹) use h(x,y)=Tr_{F/GF(4)}(xy⁵¹²). Quotient the Hermitian forms by h((M_a+T_b+T_b*)x,y), where M_a(x)=ax, T_b(x)=bx⁴, a∈GF(512), and B∋b is either GF(512) or F. Use rank-one steps. Count the rank-seven codewords A₇. With K₃ the number of ambient rank-three forms, test whether A₇|U(7,2)|/(K₃|U(3,2)||U(4,2)|) is an integer.",
    "progress_signal": "A noninteger mean number of rank-four completions rejects the code. Integrality alone is not a hit: verify neighbor counts by exact minimum coset rank before computing either Δ sign."
  },
  {
    "idea": "Use character integrality as a parameter sieve for binary bilinear-forms quotients, not a vertex search at the proposed seeds.",
    "why": "The unrestricted (7,2) seed already has nonintegral M u₂. Both proposed coefficient restrictions also fail, now at M u₁. The remaining unrestricted seeds (8,2) and (8,3) fail at M u₂ as well.",
    "compute": "For C_H={ax+bx²:b∈H}, each fixed two-dimensional image supports |H⊥|−1 dual rank-two maps: writing B=u⊗Tr(v·)+w⊗Tr(z·), orthogonality gives uv+wz=0 and u²v+w²z∈H⊥. Thus M=[m choose 2]₂(|H⊥|−1). For the trace hyperplane at m=7 and H=F₁₆ at m=8, M u₁ is respectively 21·3841/127 and 127·5291/17, neither integral. For unrestricted C_s at m=8, put r=s+1, M=255[8 choose r]₂ and θ=2^(16−r)−511. In M u₂=M(θ²−508θ−255²)/(255²·254²), the denominator contains 127² but the numerator contains only one factor of 127 for r=3,4.",
    "progress_signal": "Do not BFS these seeds: M u_i must be a sum of M binary character signs. For further explicit (m,s) with m−s≥5, require integral shell character sums and two strict predistance-polynomial score signs before attempting a regularity certificate."
  },
  {
    "idea": "Close the trace-glued binary Golay squares by a minimum-support count rather than scanning (β,γ).",
    "why": "This is an exact exclusion, not a candidate. It covers even the shorter mixed relations left open by the proposed weight-eight filter.",
    "compute": "For the 46 columns (βh,1,Tr(γh)) and (h,0,1), the binary kernel has minimum weight 3≤δ≤6: columns are distinct and the radius-three Hamming ball exceeds 8,192 syndromes. Distance-regularity forces minimum-word supports to form a ⌊δ/2⌋-design, by counting backward neighbors for even δ or lateral neighbors for odd δ at that depth. Every minimum support meets both 23-column blocks, since either block alone has minimum relation weight eight. Its first-block size J is even by the parity coordinate.",
    "progress_signal": "A design requires mean J=δ/2, already impossible at δ=3. For δ=4,5,6, the allowed even J and that mean force mean J(J−1) to be 2, 9/2, 7 respectively. The required pair-incidence mean is δ(δ−1)·23·22/(46·45), different in every case. Thus no trace gluing in the proposal is distance-regular."
  }
]
