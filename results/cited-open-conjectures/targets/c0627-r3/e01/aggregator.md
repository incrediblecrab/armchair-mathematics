[
  {
    "idea": "Search the two signed-diagonal families first. Set r=k=5, q=3^n, n≥2. Use caps A_i,B_i on ±e_i and c,d on u,v, all below q and totaling 10q−5. Test both proposed pairs (u,v): ((1,1,1,1,1),(−2,−1,0,1,1)) and ((1,1,1,3,3),(1,−1,3,1,−1)).",
    "why": "The full signed basis misses the threshold by only five terms and provably has no odd-length zero sum. This is a stronger starting obstruction than merely excluding q-term sums, and only two selected counts need to be searched.",
    "compute": "Start at q=9. For diagonal counts x≤c,y≤d, enumerate D_i≡−u_i x−v_i y mod q in [−B_i,A_i]: at most two values per axis. Put L=5q−x−y. A witness exists exactly if Σ|D_i|≤L≤Σ(A_i+B_i−|A_i−B_i−D_i|) and L≡ΣD_i mod 2. At large q, instead fix carries h_i=(D_i+u_i x+v_i y)/q with |h_i|≤|u_i|+|v_i| and odd Σh_i, and test the resulting two-variable integer polygons.",
    "progress_signal": "An explicit cap tuple with every parity-and-interval test failing certifies N_{5q}=0. No such tuple is supplied by the proposals."
  },
  {
    "idea": "Test the single-defect C_4 ring, starting with width w=4 and rank r=k=9. Use three copies of e_i and four doubled odd masks per site; flip two nonanchor bits a,b of one mask at site zero.",
    "why": "At length 7r the entire target condition reduces to one Hamming-weight equality. The smallest transfer has only 16 states, and many masks can be discarded even before constructing it.",
    "compute": "Let s=e_a XOR e_b. For omitted doubled columns D, put h=wt(s XOR XOR(D)). Exactly 3^h indexed selections extend D to length 4r if |D|=2h, and none otherwise. Sweep omissions with a 2^w-state cyclic parity transfer. At each site omitting J and producing current bit x, weight the step by 3^x z^(|J|+2(1−x)). Extract degree 2r from the product trace; this shift avoids negative degrees.",
    "progress_signal": "Four distinct columns with XOR zero immediately rule out that parameter: omitting them gives h=2 and nine witnesses. For surviving masks, a zero trace coefficient certifies a counterexample."
  },
  {
    "idea": "Search prescribed-degree multigraphs: first the rank-four K5 family, then the rank-eleven pair of K6 cliques with one bridge. Start both searches at q=9.",
    "why": "Degree feasibility gives independently checkable certificates of cost independent of the exponent. K5 is cheaper; the bridge is worth the extra cost because it imposes a length constraint on each side.",
    "compute": "For K5 use capacities m_e<q totaling 8q−4. Test for an f-factor with degrees qh_i, 0≤h_i≤3, Σh_i=8. For the bridged graph use capacities totaling 11q−6 per clique. For each bridge choice b=0,1, record on each side the attainable Σh_i with 0≤h_i≤4 and internal degrees qh_i minus b at the bridge endpoint. A witness exists iff the two side sets for the same b sum to 22 for some pair of entries.",
    "progress_signal": "On K5, discard any instance having a K4 whose three opposite-edge capacity minima sum to at least 2q: equal counts on opposite edges give a 4q-term witness. Otherwise, a violated Tutte inequality per rejected degree vector certifies the exact negative tests."
  },
  {
    "idea": "Merge the finite-window searches. Prioritize the C_3 two-run multiplicity tables, then the squarefree three-mask words, then the private-coordinate words. Use the same engine for the more expensive periodic five-term atoms over C_8.",
    "why": "The respective boundary sizes are 9, 27, 243 and 512 states, independent of rank. The two-run family is the cheapest rank scan; the private-coordinate family has the stronger obstruction that taking three terms per layer never works.",
    "compute": "For window width w, enumerate each local selection, its length l, indexed weight W and sum (v_0,…,v_w). From pending residues s, require s_0+v_0=0 mod q and shift to (s_1+v_1,…,s_{w−1}+v_{w−1},v_w) mod q with weight W z^l. Extract degree qr from the trace of the ordered product, powering repeated runs. Use the proposed 5r-term words at q=3 or 15r-term periodic products at q=8.",
    "progress_signal": "An explicit word or period and a zero coefficient certify failure. A positive coefficient rules out that word even if every selection assembled solely from local zero sums misses the target."
  },
  {
    "idea": "Search the dyadic rank-five constructions on quotient fibers 0,e_1,e_2. Prioritize the 3-by-4 half-shift table; use the marked three-fiber construction as a second search.",
    "why": "The quotient forces fiber lengths b_i q with Σb_i=5. For the half-shift lifts this leaves only 12 fiber profiles and 64 parity tables before capacity pruning, regardless of q.",
    "compute": "For the half-shift table write selected counts x=p+2y, with p binary and all row and column sums even. Put Q=q/2 and w=Σp_ij v_ij mod 2 for the proposed shifts. Enumerate nonzero-column totals C_j≡Qw_j mod q within capacity; set C_0=5q−Σ_{j>0}C_j. Test integral transportation for y with margins (b_i q−Σ_j p_ij)/2 and (C_j−Σ_i p_ij)/2 and caps floor((m_ij−p_ij)/2). For the marked variant, initialize with the marked selections, then process the ten bulk multiplicities in binary, tracking three fiber-size carries and three kernel carries.",
    "progress_signal": "For an explicit table totaling 10q−5, a failed margin or cut in every case certifies N_{5q}=0. For the marked variant the equivalent certificate is an empty terminal layer with total fiber-size carry five."
  },
  {
    "idea": "Merge the twisted inverse-pair and reversed weighted-cycle searches into one signed-edge transfer. Start at q=9, r=k=5.",
    "why": "Both have odd target length, so inverse pairs cannot alone give a witness. The reversed weighted edge additionally defeats a constant signed-difference pattern, yet both tests need only q boundary states.",
    "compute": "Write b_i=e_i+γ_i e_{i+1}, with caps A,B,C,D on e_i,−e_i,b_i,−b_i at each site. Use γ=(1,…,1,λ) with the proposed inverse-pair caps, or γ=(−2,…,−2,2) with A+B+C+D=2q−1. Let H_{A,B}(s) sum binom(A,x)binom(B,y)z^(x+y) over x−y≡s mod q. The site entry from u to v is H_{A,B}(−v−γ_{i−1}u) H_{C,D}(v). Extract degree rq from the product trace.",
    "progress_signal": "A zero coefficient for specified caps, twist and rank certifies failure. At fixed q and caps, the attainable pairs (ordinary steps, selected length) form an effective semilinear set, so whole rank classes can also be decided."
  },
  {
    "idea": "Test alternating complementary-vertex splits, beginning at q=4, d=1, r=k=5. Use caps q−1,q−d_i,d_i on e_i,1−e_i,e_i+e_{i+1}, with d_i alternating between d and q−d.",
    "why": "Without the edge terms, every zero-sum length divisible by q is divisible by 2q, excluding the actual odd multiple rq. The search measures exactly whether the restored edges repair this obstruction.",
    "compute": "Fix β, the total selected complementary count modulo q. At site i with incoming and outgoing edge counts u,v and complementary count y, the basis count is forced to x=[y−β−u−v]_q. Track length x+y+v and complementary count y mod q in a cyclic transfer, enforcing the caps and weighting by the three binomials. Accept length rq and final complementary residue β. The total selected edge count must also be (2−r)β mod q.",
    "progress_signal": "If every β has empty accepting support for an explicit (q,r,d), then N_{rq}=0; testing only the edge-deleted core does not suffice."
  },
  {
    "idea": "Merge the heavy/light cube proposals. For dyadic q>2r use 2r heavy vertices of nonzero total XOR, q−1 copies each, plus r copies of an outside vertex. For ternary q=3^n use one heavy vertex from each opposite pair of the four-cube and four distinct outside singletons.",
    "why": "These families exclude q-term witnesses and a proposed simple route to the longer target. Their common digit test handles all exponents for fixed support, although the state space grows rapidly with rank.",
    "compute": "Write a(v)=(1,v), q=p^n. Start at each possible light-selection sum. From c take a step to (c+Σ_v d_v a(v))/p for heavy digits 0≤d_v<p only when every coordinate divides exactly. After n steps accept first coordinate r. Use reachable states rather than a dense matrix; for exponent scans, a repeated reachable set proves periodicity.",
    "progress_signal": "First test with no light terms: any heavy-only witness scales by p and rules out every larger exponent for that support. A counterexample requires no accepting state from any light start at the specified exponent."
  },
  {
    "idea": "Use one forced-basis-count search for the punctured dyadic bases plus spike and the two-long-atom constructions: ternary rank four with a split direction, dyadic rank five with a triangle, and ternary rank five with sheared negative axes.",
    "why": "The long atoms miss the target by one term when combined with the short atom, but mixed selections are unrestricted by that observation. Eliminating the standard-basis counts makes the mixed-selection test substantially smaller.",
    "compute": "Separate the standard-basis body, whose caps A_i are below q. For each allowed selection of other terms with sum t and length l, the only possible basis counts are c_i=[−t_i]_q. Accept iff c_i≤A_i for all i and l+Σc_i=rq. For large q impose c+t=qz as bounded integer feasibility; for fixed small lifts use radix-p carries, forcing the standard-basis digits and using borrow bits for split or punctured caps.",
    "progress_signal": "An explicit pair of bases, all exceptional terms and caps, and infeasibility of the forced-count system certify zero. For the zero-total atom products one can equivalently search the shorter complementary length |S|−rq."
  },
  {
    "idea": "Test the transformed K5 edge body in dyadic rank five: q−1 copies per basis vector and 5q edges A(e_i+e_j), where A=(1−t)I+tP and the edge-degree vector is nonzero modulo q.",
    "why": "The coordinate-sum character leaves just four mixed layers. The degree condition excludes the all-edge selection, but unlike the ordinary K5 test, transformed degrees must be balanced by the basis body.",
    "compute": "For j=1,2,3,4 choose bounded edge counts x totaling jq, let d be their degree vector, and force b_i=[−(Ad)_i]_q. Test Σb_i=(5−j)q. At large q solve the four integer systems Ad+b=qz with the same caps and length equations rather than enumerating edge submultisets.",
    "progress_signal": "A specified t and capacity table with all four systems infeasible certify N_{5q}=0. One feasible degree profile eliminates the parameter without computing the full indexed count."
  },
  {
    "idea": "Test twisted three-coordinate interfaces first at q=3, m=2, r=k=5, using the proposed ordinary capacity matrix, closing tree and a column-sum-one invertible twist U.",
    "why": "Interface lengths are congruent modulo q; since 3∤m, a target selection uses a multiple of q on each interface. This reduces the boundary to q² states, though local table enumeration becomes expensive as q grows.",
    "compute": "For capacity matrix B and twist V enumerate 0≤X≤B. Its transition is from the row-sum vector mod q to V times the column-sum vector mod q, restricted to states of coordinate sum zero. Weight by z^(|X|/q) times the product of entrywise binomials. Extract degree 3m−1 from tr(T(A,U)^(m−1)T(D,I)).",
    "progress_signal": "A zero coefficient for explicit (q,m,U) certifies failure. For fixed q,U, closed-walk lengths and degrees give a semilinear test for all admissible m if the small-rank search warrants it."
  },
  {
    "idea": "Reserve the rank-eleven two-order flow search for later. At dyadic q≥16, use the eleven basis types and the thirty order-q/2 types 2(e_1+e_i−f_j) with the proposed caps totaling 22q−11.",
    "why": "The coordinate-sum character forces the number of lower-order terms to be ℓq. Each remaining test is a small integral flow, but there are far more carry profiles than in the rank-five transportation search.",
    "compute": "Put Q=q/2. For row carries 0≤A_i≤6 and column carries 0≤B_j≤4 set ℓ=11−ΣA_i+ΣB_j and require 0≤ℓ≤11. Test a flow of value ℓq with edge caps m_ij, row totals in [max(0,QA_i−floor(u_i/2)),QA_i], and column totals in [QB_j,QB_j+floor(v_j/2)]. Prune profiles whose total row or column intervals cannot contain ℓq.",
    "progress_signal": "For an explicit capacity table, an interval contradiction or infeasibility cut for every carry profile certifies N_{11q}=0. A feasible integral flow reconstructs a target subsequence directly."
  }
]
