[
  {
    "idea": "Six complementary Boolean pairs. Take k=r=5, q=2^a≥8, u=(1,1,1,1,1), v_i=e_i for i≤5, and v_6=e_1+e_2. Give v_i and u−v_i capacities A_i,B_i<q totaling 10q−5.",
    "why": "The first five pairs at full capacity miss the threshold by only five terms and forbid every odd multiple of q as a zero-sum length. The sixth pair can be tested with only one integer unknown per carry vector.",
    "compute": "For b∈{0,…,5}^5, let Y count selected complementary terms. Set δ_6=q(Σb_i−5)−3Y and δ_i=qb_i−Y−(v_6)_iδ_6 for i≤5. The complementary count in pair i must lie in [L_i,U_i]=[max(0,−δ_i),min(B_i,A_i−δ_i)]. Require L_i≤U_i and ΣL_i≤Y≤ΣU_i. Expanding maxima and minima gives linear inequalities in Y; intersect their bounds and round inward.",
    "progress_signal": "For explicit capacities, 7,776 empty integer intervals certify N_{5q}=0; any surviving integer gives a witness. No vanishing instance is supplied."
  },
  {
    "idea": "Order-three perturbations of opposite bases. Take k=r=5, q=3^a≥9, h=q/3. Use a_i copies of e_i, b_i of −e_i, and c_i of e_i+h(e_{i+1}−e_{i+2}), cyclically, with all capacities below q, a_i≥2, and total 10q−5.",
    "why": "The opposite bases alone forbid the target by parity just five terms below threshold. Only the selected perturbation counts modulo 3 affect the extra coordinate contributions.",
    "compute": "Choose residues 0≤s_i≤min(2,c_i) and put t_i=h(s_{i−1}−s_{i−2}). The combined positive count n_i fills [s_i,a_i+c_i−((c_i−s_i) mod 3)] because a_i≥2. For d_i∈{−1,0,1,2}, intersect this with [qd_i−t_i,qd_i−t_i+b_i], forcing the negative count to be n_i+t_i−qd_i. All five intervals must be nonempty and their sum must contain the integer q(5+Σd_i)/2.",
    "progress_signal": "Start at q=9. Rejection of every branch is an exact zero certificate, with at most 12^5 branches per capacity tuple at any exponent."
  },
  {
    "idea": "Merge the two eleven-type height lifts at k=r=5, q=2^a≥8. Use either the four units, six pair sums and all-ones point in four coordinates, or zero and the ten directed K5 edges e_j−e_i in the rank-four sum-zero module. Append the proposed height coordinate and use capacities below q totaling 10q−5.",
    "why": "Both projections forbid q-term zero sums. Give the six pair points or six non-star edges heights of odd total, with zero heights on the four units or four star edges; the remaining point may have the proposed height. This also kills the half-q profile. At q=8 the total capacity deficit from full multiplicity is only two.",
    "compute": "Enumerate counts on the six pairs or non-star edges. The remaining five counts are uniquely forced modulo q by the four projection equations and length modulo q: their augmented columns (1,v) have determinant ±3 for the units plus all-ones point, and ±1 for zero plus the star. Take least residues, enforce capacities and exact length 5q, then test the height sum modulo q.",
    "progress_signal": "Reuse the projected profiles across height assignments: each profile rules out every assignment on which its height sum vanishes. An explicit admissible assignment missed by every profile certifies N_{5q}=0."
  },
  {
    "idea": "Merge the unlifted K5 and K6 edge families. For r=k∈{4,5}, use K_{r+1} with one vertex labeled 0 and the others e_1,…,e_r. Each edge carries the sum of its labels, with multiplicity below q totaling (2q−1)r. Start at q=9 for K5 and q=3 for K6, then use higher powers of three.",
    "why": "Neither graph permits a q-edge zero sum. At length rq, the unlabeled degree condition follows from the total degree 2rq, so the exact test is a prescribed-degree subgraph problem with a short, independently checkable negative certificate.",
    "compute": "Enumerate h∈{0,…,r−1}^{r+1} with Σh_i=2r and put f_i=qh_i. For disjoint vertex sets A,B compute D=f(A)−f(B)+Σ_{v∈B}deg_{H−A}(v)−c, where c counts components U outside A∪B with f(U)+edges(U,B) odd. Tutte's factor theorem says degree vector f is attainable exactly when every D≥0.",
    "progress_signal": "One cut with D<0 for each h certifies N_{rq}=0. Try K5 first for the smaller cut space. For an all-exponent search, fixing edge support and parities makes each failed-cut inequality linear in q and the multiplicities."
  },
  {
    "idea": "Three tagged simplex layers at q=8 and odd k=r≥5. Let u_i be the standard images in C_8^r/⟨1⟩. At site i use (u_i,0), (−u_i,1), (c_i u_i,h_i) with capacities a_i,b_i,d_i∈[1,7] totaling 15, c_i∈{2,…,6}, and h_i modulo 8.",
    "why": "Without the third layer, vanishing forces equal counts from opposite layers at every site and total length divisible by 16, excluding 8r. Testing the added layer requires only eight common residues, regardless of rank.",
    "compute": "For each δ modulo 8 and each site type, list attainable pairs (j,v)=(x+y+z,y+h_i z mod 8) from bounded counts satisfying x−y+c_i z≡δ. This common-residue condition is exactly vanishing in the quotient. Group identical site types and assign nonnegative integer frequencies to their pairs, with the given type totals, Σj=8r and Σv≡0 modulo 8, summing with frequencies.",
    "progress_signal": "All eight systems infeasible certifies N_{8r}=0. Search repeated site types first: the number of frequency variables then stays small as rank grows."
  },
  {
    "idea": "Simplex-tagged layers with small payload dimension. Test the reflected tetrahedra at k=r=5, q=2^a≥8: tag three layers by (1,0),(0,1),(0,0), with payloads V,−V,MV for V={0,e_1,e_2,e_3}, det M=1, capacities below q totaling 10q−5. Also test the two cube layers at k=r=4, q=3^a≥9, with tags 0,1, payloads {0,1}^3 and its image under (s,t,u)↦(s+t,t+u,u+s), each layer of length 4q−2 and each capacity below q.",
    "why": "The tags force each layer to supply a multiple of q. The reflected tetrahedral pair alone can supply only an even multiple in a zero sum; neither cube alone supplies a q-term zero sum.",
    "compute": "For each layer and allowed length jq, tabulate its attainable payload sums in C_q^3. For a tetrahedron, a proposed sum determines the three non-origin counts modulo q by inverting its payload basis; the length determines the origin count. For a cube use bounded subset-sum DP. Combine tables only for lengths totaling kq and payloads totaling zero.",
    "progress_signal": "For the cubes there are just three complementary-length intersections, j=1,2,3. For the tetrahedra, two payload residues determine the third. Empty joins for explicit capacities certify vanishing without searching C_q^r."
  },
  {
    "idea": "Width-three binary supports at q=4, k=r=6m+5. In C_4×C_4^{r−1}, take three copies of (1,v) for each of (7r−5)/3 distinct nonzero binary suffixes v supported within three consecutive coordinates. Add (2,2u) for u∈B={0,e_1,e_2,e_{r−2},e_{r−1}}.",
    "why": "At length 4r the first coordinate permits either no low-order terms or exactly four. The suffix check costs only O(r²) arithmetic operations per support, making higher-rank tests practical.",
    "compute": "For I empty or a four-element subset of B, sweep high-order types by their leftmost coordinate, selecting 0,…,3 copies. Enforce suffix target −2Σ_{u∈I}u modulo 4 as each coordinate closes. Retain the selected length and two pending residues; test final length 4r−|I|.",
    "progress_signal": "Skip r=5: every ten-point support A works positively. Choose four low terms I with XOR(I)≠XOR(A). Every nonzero four-bit difference occurs between two members of A since |A|>8. Omit a pair with difference XOR(A) XOR XOR(I), take two copies of the other eight types and the four low terms: length 20, sum zero. Start the six exact DP tests at r=11."
  },
  {
    "idea": "Two extra antipodal directions at q=3^a≥9, odd k=r with 5≤r≤4(q−1) and 3∤r. Write v_H for the all-ones sign vector flipped on H. Use v_∅ and v_{ {i} } for i=2,…,r as a basis; add v_{I∪J},v_{J∪K} for a nonempty three-part partition of {2,…,r}. Give each direction and its negative capacities below q totaling (2q−1)r.",
    "why": "Full opposite basis pairs forbid every odd length only r terms below threshold. Even with the extra directions there is no q-term zero sum: in each coordinate all q signs would have to agree.",
    "compute": "Enumerate the two extra signed count differences. Their negative sum forces each basis difference modulo q, with at most two lifts d in its capacity range [−b,a]. For a fixed lift the attainable lengths are exactly |d|,|d|+2,…,min(2a−d,2b+d). Combine these intervals by parity-aware reachability up to rq.",
    "progress_signal": "If rq is absent for all extra-difference pairs, the tuple certifies N_{rq}=0. The zero test takes O(q²r·rq) time; canonicalizing capacities within partition classes reduces duplicate searches."
  },
  {
    "idea": "Merge the rank-five two-atom constructions at q=2^a. Close a standard basis block and an odd-determinant column basis block, each with q−1 copies per direction, by adjoining its negative sum. Pad with three zeros or a triangle u,v,−u−v independent in its first two vectors modulo 2. In the split variant with zero padding, replace m copies of each f_i, i=2,…,5, by f_i+f_{i−1} before closing, with 1≤m≤q−2.",
    "why": "Each large atom has length 5q−4; one atom plus all padding is one short. All variants have length 10q−5 and total sum zero, so the same complement test applies. For unsplit bases, discard M1≡1 modulo 2 immediately: half of every basis block already gives a witness.",
    "compute": "Choose a subset of the two closing terms and three padding terms, of size l and sum h. Choose bounded second-block counts t_j on its nonclosing types w_j. The first-block counts are uniquely x_i=[−h_i−Σ_j t_j(w_j)_i]_q. Test l+Σt_j+Σx_i=5q−5, the complementary length. Equivalently replace each residue by a bounded integer carry and use exact integer feasibility.",
    "progress_signal": "Exhaustion of the 32 singleton masks certifies vanishing. Test the unsplit three-zero variant first, then triangle padding, then the split block: splitting increases the free copy counts from five to nine."
  },
  {
    "idea": "Punctured square fibers. Take q=2^a≥4, k=r=m+1, m≥4. Give m fibers distinct tags 0,e_1,…,e_{m−1}; each carries three corners of {0,1}², omitting 00 for the zero tag. Use capacities below q shared by fibers with the same missing corner, totaling (2q−1)(m+1).",
    "why": "Each fiber must supply 0, q or 2q terms, and at least one must supply 2q. No nonempty such choice cancels within its own fiber. Only two payload residues need to be tracked across fibers.",
    "compute": "For each fiber tabulate (d,x,y) from bounded corner counts of total dq, reducing the payload (x,y) modulo q. Multiply the tables by Boolean convolution, grouping repeated fiber types. Test for (m+1,0,0). Absence is equivalent to zero indexed count because every bounded profile is realizable.",
    "progress_signal": "The proposed q=m=4 seed is not a counterexample. In missing-corner order 00,10,01,11, attainable lengths 8,4,4,4 give payloads (5,5),(0,1),(1,0),(2,2). Their sum is (8,8), with all tags zero modulo 4. Search other capacity profiles."
  },
  {
    "idea": "Affine pairs of lifted atoms at q=3^a, k=r=2q. Let A contain q−1 copies each of 0,e_1,…,e_r and one copy of u=Σe_i. Use A and f(A), where f(g)=w+L(g) and L(e_i)=c_i e_i+Σ_{j<i}e_j with unit c_i.",
    "why": "Each block lifted by g↦(g,1) is an atom, so neither admits a proper zero sum of length divisible by q. Their total length is the threshold. Triangularity permits an exact search even though the rank grows with q.",
    "compute": "Fix closing bits E,F and guess h, the second-block selection size modulo q. Sweep i downward with suffix residue v initially zero. Choosing y copies of f(e_i) forces x=[−E−h w_i−v−c_i(y+F)]_q copies of e_i; update v←v+y+F modulo q and track length. At the end take [h−F−v]_q copies of f(0), since rF≡0, and fill to rq with at most q−1 zeros.",
    "progress_signal": "Start at q=3,r=6. Failure of every terminal fill over all guesses certifies N_{rq}=0; attainable-length bitsets require O(rq³) shifts per parameter tuple."
  },
  {
    "idea": "Cyclic concatenations of two affine block types. Take q=3^a≥9, b=m+n with m,n≥1 and 3∤b, k=r=2b. Let B contain q−1 copies each of 0,e_1,e_2,e_3 and two of (1,1,1). Embed m copies of F(B) followed by n of H(B) in cyclic coordinate triples (u_i,v_i,u_{i+1}), for invertible affine F,H.",
    "why": "The only positive multiple-of-q zero-sum length in a single block is 3q, which cannot tile the target 2bq. Shared-coordinate cancellations are the remaining issue; the boundary has only q states.",
    "compute": "For J=F,H form T_J[s,t] by tabulating bounded selections with local sum (−s,0,t), recording length as polynomial degree and indexed choices by binomial weights. The exact count is the degree-2bq coefficient of trace(T_F^m T_H^n). Each selection fixes its boundary residues uniquely, so the trace does not overcount.",
    "progress_signal": "A zero coefficient for explicit maps and run lengths certifies a counterexample. If many run lengths are needed for fixed maps, the attainable triples (m,n,length) form an effectively semilinear set; intersect with length=2q(m+n) before ruling out a rank family."
  }
]
