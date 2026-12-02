[
  {
    "idea": "Test the rank-13 two-control Vámos switch first. For J⊆[4], C⊆{5,6}, set F(J∪C)=V_e(J)+(2−|C|)|J|+c_|C|, with c=(0,5,9). V_e has values 0,2,3,4 by set size, except V_e(e)=4. In control order ∅,5,6,56, test both exceptional-pair schedules (34,13,24,12) and (34,13,12,24).",
    "why": "One flag can encounter two changes of exceptional pair. The two schedules are genuinely different: the initial and final pairs are disjoint in the first and intersect in the second. Neither is the logged five-block switch, and the smallest size vector has only 22,500 occupancy states.",
    "compute": "Verify monotonicity and submodularity on the 64 masks. Start at n=(4,4,4,4,5,5), then enlarge the controls asymmetrically. Use R(v)=min_D(F(D)+Σ_{i∉D}v_i); retain v iff every available unit increment raises R. For flat types v≤w use N_vw=∏binom(n_i−v_i,w_i−v_i). For this and subsequent tests compute P_top=1 and P_v=(−x)^(r−R(v))−Σ_{w>v}N_vw(−1)^d(1+x+⋯+x^d)P_w, d=R(w)−R(v); H=P_bottom. Reuse the same computation for shared allowances k=1,2 by replacing R(v) with min(Σv_i,R(v)+k).",
    "progress_signal": "For every entry, the decisive output is an explicit instance, H, and exact Sturm variations. Remove any factor of x and take the square-free part Q; V_Q(−∞)−V_Q(0)<deg Q certifies failure. Repeated negative roots or missed separators do not. No such deficit is established in the log."
  },
  {
    "idea": "Perturb PG(6,q)⊕PG(1,q) inside a rank-4 patch. Write the summands as A and B, fix a plane T⊂A, and first add k=q^p generic projective points of T⊕B, starting at q=4 and p=1,2,3.",
    "why": "This tests the proposed limiting collision at −1 with finite, exact matroids. The generic version is especially inexpensive: a flat containing fewer than all new points contains at most three.",
    "compute": "Use four independent indeterminates per new point over F_q. If the selected A-points span W of dimension a, j=dim(W∩T), the selected B-points have rank b, and c new points are selected, the rank is a+min(b+c,4−j). For W⊆W′ of type (a′,j′), put δ=j′−j and η=a′−a−δ; the extension count is q^((2−j′)η)[2−j choose δ]_q[5−a+j choose η]_q. Multiply by subset-extension counts on B and the new points. As a structured comparison at q=5, add the projective graphs of I and [[0,−1],[1,u]] for u=0,1,2. Enumerate patch spans Y; an extension adding l new dimensions outside the patch from outside dimension i has multiplicity [5−i choose l]_q q^((2−dim(Y′∩T))l) for Y⊆Y′.",
    "progress_signal": "A deficient Sturm count must occur at a finite (q,p) or (q,u). For fixed p the generic counts are polynomial in q, so exact subresultants can extend a finite sweep to whole parameter intervals."
  },
  {
    "idea": "Exhaust the rational two-gain ladder. Use four upward rungs, both rightward rails and both rightward diagonals in each cell. Append two gain rows to reduced incidence: rungs and bottom rails get (0,0), top rails (1,0), rising diagonals (0,1), and falling diagonals (1,a_i), with a=(0,t,1−t).",
    "why": "Disjoint cycles can compete for the same gain direction. Only 16 edges are needed, and an exact finite calculation covers every rational t, not merely a parameter sample.",
    "compute": "For each of 65,536 subsets choose a spanning forest. Its rank is 8 minus its component count, including isolates, plus the rank of the fundamental-cycle gain vectors. Collect roots of their nonzero coordinates and two-by-two minors. These are affine in t because every first coordinate is constant. Test each rational exceptional value and one integer outside the list; deduplicate identical rank tables before extracting flats and computing H.",
    "progress_signal": "A failed rank table gives an explicit rational t and Sturm certificate. Full counts on every distinct table exclude the entire rational ladder family."
  },
  {
    "idea": "Glue two Pappus twins at point 9 by a 2-sum, then dualize. On each side the nontrivial lines are 123,456,157,247,168,348,269,359, optionally 789. Test the three unordered toggle settings.",
    "why": "This is a cheap rank-11 test distinct from parallel expansion of one twin. There is an independent interaction checksum: the mixed difference of the dual hyperplane count is 25.",
    "compute": "On the 16 remaining elements compute r_N(S)=r_1(S_1)+r_2(S_2)−1[9 is spanned on both sides], then r_M(S)=|S|−5+r_N(E∖S). Filter the 65,536 masks by single-element rank increases. A related rank-9 test attaches pointed PG(2,q_i) petals by 2-sums at 7,8,9 of one twin, q_i∈{2,3,4}. Its rank is Σr_i(X_i)+r_core(X_0∪D)−|D|, where D consists of ports spanned in their petals. Each deleted petal needs only five flat types: empty, point, port line minus port, nonport line, full.",
    "progress_signal": "Check the mixed difference 25 before trusting the rank-11 computation. For the petals, two points spanning each removed port give joint rank 5 with line 789 and 6 without it. Sturm-test the individual matroids, not their differences."
  },
  {
    "idea": "Twist the common plane of PG(4,q) and PG(5,q). Over K=F_(q²), use projective columns (s,u,0) and (Ts,0,v), where s,u,v have dimensions 2,3,4 over F_q. Let T act on slopes by z, z+α, or αz, with α∉F_q. Start at q=2, α²+α+1=0.",
    "why": "The local geometries stay fixed while their sublines share q+1, one, or two directions. Keeping the actual trace on the common plane makes this rank-9 calculation small without discarding the incidence being tested.",
    "compute": "For local flats of ranks i,j with K-traces L,R, the union rank is i+j−dim(L∩R). Keep a pair iff every one-rank local extension increases this rank. On a side of rank d, for a prescribed attainable L′⊇L and target rank k, let b=k−dim L′−i+dim L. The extension count is q^((2−dim L′)b)[d−2−i+dim L choose b]_q, zero for inadmissible b. Multiply the two side counts in the recurrence; coincident columns may be kept as parallel elements.",
    "progress_signal": "Verify the three subline intersection sizes, then compare exact root counts. A certificate specifies q, α, T and the polynomial of that twist; a difference between twists is not enough."
  },
  {
    "idea": "Vary triple balance while fixing pairwise balance in a marked theta graph. Use three directed paths of lengths 3,3,4 from s to t, all nine coordinate columns, and arc columns e_u−g e_v. Only terminal arcs have variable gains.",
    "why": "This isolates precisely what the bicircular forest exclusion does not test: balanced cycles sharing a path. The smallest twins have 22 columns and identical pairwise balance counts.",
    "compute": "For k≥1 and 0≤h≤k, assign distinct positive integer gains to the seven Venn regions of the terminal gain sets: h in the triple region, k−h in each pair-only region, h in each singleton-only region. Begin at k=1. The subset rank is 9 minus the number of unmarked components in which every cycle has gain product one, counting isolates and inverting backward gains. Reuse this oracle on the 3×3 grid: take horizontal and left-column vertical gains one, and remaining vertical gains 2^a for a∈{−1,0,1}; retain or omit the center coordinate. Skip fully marked instances with no balanced cycle, which reduce to the excluded bicircular case.",
    "progress_signal": "At fixed k the pairwise intersections must all have size k while the triple intersection runs from 0 to k. Compute H and its Sturm count separately at each setting; changed coefficients or failed Boolean-root signs are diagnostics only."
  },
  {
    "idea": "Take the free product of a Pappus twin L with the dual of an independently chosen twin N, using the line lists above. In N allow parallel classes of sizes a,b,c∈{1,2} at 7,8,9.",
    "why": "Unlike the logged dualized twins, this transfers unused rank between two matroids. At unit sizes, selecting 789 on the left and 1 through 6 on the right gives a basis exactly when neither twin has line 789.",
    "compute": "For left and right selections S,T use R(S,T)=|T|+min(r_L(S),r_N(E(N)∖T)). Start with the four unit-size toggle choices, each with 2^18 subset ranks; enlarge the classes only afterward. Extract flats by rank increments and apply the recurrence.",
    "progress_signal": "At unit sizes with both optional lines present, check H(0)=1722. A hit must identify the two toggles, class sizes, H and the deficient Sturm count."
  },
  {
    "idea": "Partially lift a binary spike. For v=(1,…,1)∈F₂⁸ take (v,0), (0,1), and on each leg i the columns (e_i,0),(e_i+v,1_Y(i)); on legs in D also include the opposite height of the second column.",
    "why": "Changing height can toggle dependence without changing the projected transversal. This is not the unequal-leg spike test, and coordinate symmetry leaves only 35 profiles with all four regions of D,Y nonempty.",
    "compute": "Start with D={1,2}, Y={2,3,4,5}, then take one representative per positive composition of 8 into the sizes of D∩Y, D∖Y, Y∖D and the complement. Generate flats by binary-span closure and use actual containment in the recurrence.",
    "progress_signal": "For a default-height transversal using second columns on S, dependence must occur exactly when |S| is odd and |S∩Y| is even. For any Sturm deficit, independently rebuild H from rank-selected flags."
  },
  {
    "idea": "Give the seven-cycle bicircular matroid a shared uniform allowance. Put a loop at each vertex, one or two copies on each cycle edge, and take the union with U_k on the same ground set for k=2,3,4.",
    "why": "The allowance can be spent in separate components that later merge. The logged forest calculation is for the original bicircular rank, not this modified rank. Start with all edges doubled and k=2, where the natural path constraints also violate the packing bound.",
    "compute": "For a selection S let δ=Σ_C max(0,|E(C)|−|V(C)|). Use R(S)=|S|−max(0,δ−k). Enumerate doubling masks up to dihedral symmetry; within each use loop masks and edge occupancies. Test flatness by unit increments and weight each nested extension by ∏binom(m_i−s_i,t_i−s_i). Skip any instance identified as paving.",
    "progress_signal": "One nonpaving mask and allowance with deficient Sturm count suffice. If all pass, the exclusion is limited to the specified multiplicities and allowances."
  },
  {
    "idea": "Replace the cyclic transversal supports by actual finite-field columns. First use F₃ on indices modulo 9 with e_i, A_i=e_i+e_{i+1}+e_{i+3}, B_i=e_i+e_{i+2}+λ_i e_{i+3}, λ_i=±1.",
    "why": "Determinant cancellation is absent from the logged Hall-rank calculation. Adjacent positive signs create two four-circuits sharing a column inside a proper rank-5 span. This is promising but costs more because flats must be generated from the representation.",
    "compute": "Start with only λ_0=λ_1 positive, then test the 60 rotation classes. Deduplicate flat spans by finite-field row reduction. The binary lift variant uses indices modulo 7, both unsigned triple supports, and fibers (A_i,t d₁),(B_i,t d₂),(e_i,t(d₁+d₂)) for t∈F₂ and basis d₁,d₂ of F₂². Test the 16 retention masks for (Σe_i,0),(0,d₁),(0,d₂),(0,d₁+d₂). Use span containment, never matching rank.",
    "progress_signal": "In the ternary case {A_i,B_i,e_{i+1},e_{i+2}} must have rank 3 at λ_i=1 and rank 4 at λ_i=−1. Record a failing sign pattern or binary retention mask only after exact inversion and a deficient root count for its own H."
  }
]
