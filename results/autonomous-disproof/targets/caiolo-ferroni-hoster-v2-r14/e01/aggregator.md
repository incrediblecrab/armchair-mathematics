[
  {
    "idea": "1. Test rank-6 and rank-7 projective geometries with a flat deleted or with only selected pencil directions retained.",
    "why": "Best first test: only the first flat in a flag has a modified count. In the pencil family, two exact gamma-polynomial evaluations determine the dependence on the number of retained directions.",
    "compute": "Write G(a,b) for the Gaussian binomial at q. In F_q^n, delete a k-space and truncate to rank r in {6,7}: the number of rank-j proper flats is N_j=G(n,j)-G(k,j). For the pencil take n=r, exclude the quotient kernel, and retain m of the q+1 directions in a two-dimensional quotient: N_j=G(n,j)-G(n-2,j)-(q+1-m)(G(n-1,j)-G(n-2,j)). In both cases f({j1<...<js})=N_j1 times the product of G(n-ji,j(i+1)-ji) over successive ranks; f(empty)=1. The flag transform used below is Theorem 4.9: set β(D)=Σ_{T⊆D}(-1)^(|D|-|T|)f(T), then Γ(z)=Σ_S β([r-1] minus S)z^|S| over nonconsecutive S⊆[r-2], where [j]={1,...,j}. This gives H*(x)=(1+x)^(r-1)Γ(x/(1+x)^2).",
    "progress_signal": "For the pencil, disc(Γ) has degree at most 2 in m at rank 6 and 4 at rank 7. Isolate its negative intervals and test for integers 2≤m≤q+1. For one deleted flat, fix q and codimension n-k: the discriminant has degree at most 10 or 24 in q^n. An admissible parameter, Γ, and its negative discriminant certify failure."
  },
  {
    "idea": "2. Enrich one line of PG(6,q) with n nonrational points.",
    "why": "The unperturbed normalized polynomial tends to (1+x)^6. The perturbation targets that sixfold root while keeping every coefficient affine in n.",
    "compute": "Over F_q(t), add [e1+t^i e2] for 1≤i≤n. Let P_k be the k-dimensional subspace lattice, C_j=P_j×P_1, and T_k the enriched lattice. The subflat types in T_k are P_j with multiplicity G(k,j)-G(k-2,j-2), T_j with multiplicity G(k-2,j-2), and C_j of rank j+1 with multiplicity n q^(2j)G(k-2,j). Omit the top and impossible dimensions. Count flags downward, using ordinary subspace and product counts in P and C, then apply the flag transform.",
    "progress_signal": "At fixed q compute the cubic Γ at n=0 and 1, interpolate its coefficients, and isolate the negative intervals of its discriminant, of degree at most 4 in n. This decides every n≥0 at that q; the limiting multiple root alone is not evidence of failure."
  },
  {
    "idea": "3. Test PG(6,q) ⊕ U(2,n), then PG(8,q) ⊕ V₈ with the same product-lattice calculation.",
    "why": "Both have a normalized limit with at least four roots coalescing at −1. The line factor costs only 24 states; the Vámos factor gives a nonrepresentable comparison in 60 states.",
    "compute": "Count flags downward in states (i,F), with i a projective vector dimension and F a flat type of the other factor. A transition to (a,E) has multiplicity G(i,a) times the number of type-E subflats of F. For V₈ use four pairs A,B,C,D, excluding their five pair-unions other than C∪D from the four-element bases; enumerate its flats once and group them as empty, point, pair, ordinary triple, exceptional four-flat, and whole. Apply the flag transform to get a quartic Γ for the line product and a sextic for the Vámos product.",
    "progress_signal": "Use a Sturm count on Γ/gcd(Γ,Γ′), not the sign of a quartic or sextic discriminant alone. Fewer negative roots than its degree certifies failure. Start with the line product: its coefficients are affine in n, so 15 Hermite principal minors also give an exact sign-interval search in n at fixed q."
  },
  {
    "idea": "4. Test truncated products of uniform blocks, escalating from two blocks to nested laminar constraints.",
    "why": "The two-block case needs only 15 evaluations for its entire gamma polynomial. Nested truncations then vary which branches of a flag can saturate together, without increasing the degree of the root test.",
    "compute": "Start with T₇(U(3,m)⊕U(5,n)), m≥4,n≥6, where T denotes truncation. For a uniform leaf of size N and cap c, a rank-i flat has binom(N-i,j-i) extensions to j<c and one to j=c. Multiply child extension matrices by Kronecker product; at T_h retain types below rank h and append one top. Count flags and apply the flag transform. Next use T₇(T₄(U(3,a)⊕U(2,b))⊕T₅(U(3,c)⊕U(3,d))), or k clusters of m disjoint n-point lines with caps 2 per line, 4 per cluster, and 7 overall.",
    "progress_signal": "Interpolate the first cubic Γ on {4,5,6}×{6,...,10}. The balanced slice (m,n)=(t²+3,2t+5) is then free: isolate its discriminant of degree at most 32 in t. The four-block version needs 54 evaluations by multidegree (2,1,2,2). For repeated clusters, fix m,n and isolate in k: a proper flag uses at most six clusters. Report a tuple and negative cubic discriminant."
  },
  {
    "idea": "5. Compare a projective parallel connection with its 2-sum, then enlarge the shared flat.",
    "why": "The connection and 2-sum give two rank-6 tests from almost identical flag data. Independent field orders vary the two sides separately; a larger common flat changes their incidence pattern.",
    "compute": "Parallel-connect PG(2,q) and PG(3,s) at p. A flat is a pair of summand flats with equal p-containment status e and rank i+j-e. Count flags by multiplying Gaussian subspace counts on the two sides, conditioned on that status. For the 2-sum delete just the singleton-flat state {p} from the flag calculation: every larger flat containing p contains a whole line through p, hence is still spanned after deletion. For a common c-space over one field, take all points in an a-space or b-space meeting there and truncate to rank 6. The number of subflats of type (i,j,k), rank i+j-k, is G(c,k)G(a-c,i-k)G(b-c,j-k)q^((c-k)(i+j-2k)); iterate this formula down flags.",
    "progress_signal": "Compare the two exact quadratic gamma discriminants at the same (q,s). At fixed q isolate in s and require a prime power in a negative interval. For the larger intersection, (a,b,c)=(2h,2h,h), h≥3, gives a univariate sign test in q^h."
  },
  {
    "idea": "6. Test full-fiber lifts: parallel affine planes and lifted conic directions share one subflat-count formula.",
    "why": "Both are small rank-6 calculations. One varies how many independent planes a flag visits; the other retains a projective core and distinguishes secants from the full quotient.",
    "compute": "For the planes, take columns (e_i,w), 1≤i≤m, w∈F_q², and truncate to rank 6, m≥4. For the conic, use F_q³⊕F_q³, retain the first summand's points and all points projecting to [1:t:t²], 0≤t<m, for prime q≥5 and 4≤m≤q. Type (a,d) records core-intersection and projection dimensions. The number of type-(i,j) subflats is G(a,i)q^((a-i)j)b(d,j). For planes use b(d,j)=binom(d,j) and exclude nonempty pure-core types. For the conic use the same b for d<3 and b(3,0..3)=(1,m,binom(m,2),1). Count proper flags downward and apply the flag transform.",
    "progress_signal": "At fixed q the quadratic gamma discriminant has degree at most 10 in m for planes and 4 for the conic. Exact isolation tests all admissible m; any negative value gives the parameter, gamma coefficients, and certificate."
  },
  {
    "idea": "7. Truncate PG(3,q) ⊕ U(n,n) to rank 6, n≥6.",
    "why": "This is a low-cost test of competing projective and Boolean counts. The scales n near q, q², and q³ give specific places to start without treating a finite scan as exhaustive.",
    "compute": "Start at type (4,n). Count flags downward through proper types (i,j) with i+j≤5; a transition from (i,j) to (a,b) has multiplicity G(i,a)binom(j,b). Apply the rank-6 flag transform. Each flag count has degree at most 5 in n because its largest proper flat uses at most five Boolean elements.",
    "progress_signal": "Six consecutive n-values at fixed q recover all three gamma coefficients. Isolate the resulting degree-at-most-10 discriminant in n; a negative interval containing an integer n≥6 gives an exact witness."
  },
  {
    "idea": "8. Test both rank-8 Vámos-pattern block expansions in the same profile search.",
    "why": "The exceptional block pair spans, while five other pairs have rank 6 or 7. Unequal block sizes can emphasize that asymmetry. This costs more than the rank-6 tests but still ends in one cubic discriminant.",
    "compute": "Use four blocks E_i of sizes n_i≥4. Set b(empty)=0, singleton values 4, five pair values h∈{6,7}, and all other nonempty values 8, including b({3,4})=8. Use the expansion rank r(X)=min_J(b(J)+Σ_{i∉J}|X∩E_i|). For each h retain the profiles v_i∈{0,1,2,3,n_i} for which adding to every nonfull coordinate raises rank. A fixed flat of profile w contains ∏_i binom(w_i,v_i) flats of retained profile v≤w. Count flags downward and apply the flag transform.",
    "progress_signal": "Test unequal sizes first. For each h, the grid {5,6,7,8}⁴ recovers Γ exactly: along a descending flag each block leaves its full state at most once and then has at most three points. A tuple, h, and a negative cubic discriminant certify failure."
  },
  {
    "idea": "9. Test cyclic gain expansions of K₃,₄ for every integer m≥2.",
    "why": "There is only one parameter, and seven exact evaluations decide the whole family after interpolation. The cost is enumerating admissible partitions of seven vertices.",
    "compute": "Use columns e_i−ζ^k e_j across the bipartition, 0≤k<m, for a primitive m-th root ζ. Encode a flat by its zero set and surviving blocks. The zero set is empty or meets both sides; each surviving block is a singleton or meets both sides. Rank is seven minus the number of surviving blocks. In a coarsening, a surviving new block merging b old blocks contributes m^(b-1); absorbed blocks contribute 1. Multiply these weights along flags and apply the rank-7 flag transform.",
    "progress_signal": "Each flag weight has m-degree at most 6. Interpolate Γ at m=2,...,8, isolate the roots of its degree-at-most-24 discriminant, and check its negative intervals for integers m≥2. No such integer rules out this entire family."
  },
  {
    "idea": "10. Test rational leg matroids by varying the number of compatible transversals.",
    "why": "This changes the hyperplanes without changing the lower-rank flats. At rank 6, one baseline calculation suffices for every shift with the same leg sizes.",
    "compute": "Take a basis p,e₁,...,e₅ of Q⁶, put e₆=−Σe_i over i=1,...,5, and retain [p] and [e_i+(a−t·1_{i=6})p] for 0≤a<n_i, n_i≥2. Compute the baseline gamma vector (A,B,C) at t=−1 by enumerating flats via rational rank and applying the flag transform. Set Z=[y^t]∏_i(1+y+...+y^(n_i−1)). Each compatible transversal replaces six Boolean rank-5 hyperplane restrictions by one U(5,6) restriction; the resulting gamma vector is (A−Z,B−52Z,C−136Z).",
    "progress_signal": "Test (B−52Z)²−4(A−Z)(C−136Z) only at attainable Z. A negative value must be reported with the actual leg sizes and shift, not merely a formal value of Z. Higher ranks can use the same construction with an exact Sturm test."
  },
  {
    "idea": "11. Continue the complete-graph cycle-matroid recurrence at K₁₀.",
    "why": "Very cheap per graph, but the next two cases beyond the paper's examples support the conjecture. This is a lower-priority counterexample search and a useful exact comparison.",
    "compute": "With c(a,b) the unsigned Stirling numbers of the first kind, set U₁=1 and U_a=Σ_{b=1}^{a-2}c(a,b)(x+...+x^(a-b-1))U_b. Then H* for K_n is Σ_b c(n,b)U_b: c(a,b) sums the absolute Möbius weights of coarsenings from a blocks to b. Extract Γ using rank n−1. Prefix sums give all polynomials through n in O(n³) integer operations.",
    "progress_signal": "The recurrence gives Γ₈=5040+147518z+416724z²+85680z³ and Γ₉=40320+2055688z+10985234z²+7418160z³. Their signs are respectively (−,+,−,+) at (−5,−1,−1/10,0) and (−2,−1,−1/10,0), certifying three negative roots each. For n≥10, report n, Γ, and exact Sturm endpoint signs if its square-free part has fewer negative roots than its degree."
  }
]
