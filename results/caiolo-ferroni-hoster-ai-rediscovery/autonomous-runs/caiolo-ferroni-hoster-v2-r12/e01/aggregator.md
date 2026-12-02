[
  {
    "idea": "Test the fourfold root collision in PG(6,q) ⊕ U(2,n), starting with n=3 and q=2^m.",
    "why": "This has the clearest target: as q grows, four zeros approach −1. Unlike a nonreal zero of an interval characteristic polynomial, this collision occurs in the dual Chow polynomial itself. Only 24 states are needed.",
    "compute": "Put u=1/q, v=1/(n−1), and J_d=x+⋯+x^(d−1), with J_1=0. For 0≤i≤7, 0≤j≤2, compute P_ij=1+Σ [i choose k]_u b_jl J_d P_kl over k≤i, l≤j, d=i+j−k−l≥2; the bracket is Gaussian, b_21=1+v, and all other b_jl=1. The penultimate-flat recurrence gives H*=(n−1)q^21 P_72. Extract G from P_72=(1+x)^8 G(x/(1+x)^2). At u=0, G=1+(13+7v)t+15(1+v)t², explaining the collision.",
    "progress_signal": "For a specific (q,n), a Sturm count on (−∞,0) below deg(G/gcd(G,G′)) for that square-free polynomial certifies failure. On the n=3 slice, isolating the zeros of the Hermite principal minors of y^4 G(1/y) in u tests the entire q=2^m tail. The collision alone is not a certificate."
  },
  {
    "idea": "Decide all rank-seven truncations of the cycle matroids of K_{2,n}, n≥7, by seven evaluations.",
    "why": "This is the cheapest proposed test that can settle an entire unbounded graphic family. Every proper flag uses at most six of the n two-edge paths.",
    "compute": "A proper flat is S_i (one edge on each of i paths, rank i) or W_i (i whole paths, rank i+1, i≥1). Inside S_j there are binom(j,i) flats S_i; inside W_j there are binom(j,i) flats W_i and 2^i binom(j,i) flats S_i. Use W_n for the top's subflat counts but give it rank seven. Multiply counts down flags to get f(T), with f(∅)=1. For this and the flag searches below, use Theorem 4.9: β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T), and G(t)=Σ_S β([r−1]∖S)t^|S| over nonconsecutive S⊆[r−2]. Then H*=(1+x)^(r−1)G(x/(1+x)^2).",
    "progress_signal": "Each coefficient of G has degree at most six in n, so n=7,…,13 determines it exactly. Isolate the negative-sign intervals of disc_y(y³G(1/y)), of degree at most 24 in n. An integer n≥7 in one gives a certificate; no such integer rules out the entire family."
  },
  {
    "idea": "Search the rank-seven truncation of U(2,n₁) ⊕ U(2,n₂) ⊕ U(2,n₃) ⊕ U(2,n₄), with all nᵢ≥3.",
    "why": "Five exact evaluations recover four independently variable line sizes. This makes strongly unequal sizes as cheap to evaluate as the equal-size case.",
    "compute": "Proper flat types are a∈{0,1,2}⁴ with Σaᵢ≤6, denoting empty, singleton, or full blocks. Along a chain of types, multiply by nᵢ exactly once if block i appears as a singleton, and otherwise by 1. Sum to obtain the flag counts and hence G. Its coefficients are symmetric and affine in each nᵢ separately, so the five evaluations with k sizes equal to 4 and 4−k equal to 3, k=0,…,4, determine G by multilinear interpolation.",
    "progress_signal": "Compute D=disc_y(y³G(1/y)). Isolate its negative intervals on integer parameter rays, prioritizing unequal growth rates. A tuple and its exact D<0 suffice; the proposed nonreal interval roots do not."
  },
  {
    "idea": "Search the rank-six and rank-eight Vámos block constructions with one flat-profile algorithm.",
    "why": "These test overlapping dependent block pairs rather than a homogeneous geometry. The rank-eight variant has a cubic root test; the rank-six variant allows four independent block sizes.",
    "compute": "On four indices let v(∅)=0, v({i})=2, v({i,j})=3 except v({3,4})=4, and v=4 on larger sets. Use f(S)=v(S)+|S∩{1,2}| in rank six or f=2v in rank eight. On block counts a take rank min_S(f(S)+Σ_{i∉S}aᵢ). With cᵢ=f({i}), enumerate aᵢ∈{0,…,cᵢ−1,Nᵢ}; retain profiles where adding a point in any nonfull block raises rank. A downward flag step a→b has multiplicity ∏ binom(aᵢ,bᵢ). Compute G from these flags.",
    "progress_signal": "In rank six, the 36 tuples cᵢ≤Nᵢ≤2cᵢ−1 determine G: a flag selects at most cᵢ−1 individual points per block. In rank eight use N=(m,m,n,n); degrees are at most six in m and n separately, so the 7×7 grid 4,…,10 suffices. Seek a negative discriminant of y²G(1/y) or y³G(1/y), respectively, at admissible integer sizes."
  },
  {
    "idea": "Merge the parallel affine slices and deleted hyperplane pencils into one rank-six/rank-seven scan.",
    "why": "Keeping k projective directions in a two-dimensional quotient deletes m=p+1−k pencil hyperplanes. The flag counts depend only on m, not on the choice of directions. One quadratic or quartic sign test per prime covers every slice count.",
    "compute": "In F_p^r, r=6 or 7, retain projective points outside m distinct hyperplanes of a pencil, 1≤m≤p−1. In the opposite flat lattice the proper rank-j count is N_j=[r choose j]_p−m[r−1 choose j−1]_p+(m−1)[r−2 choose j−2]_p, with invalid Gaussian binomials zero. For nonempty T={t₁<⋯<t_h}, f(T)=N_{t_h}∏_{i<h}[t_{i+1} choose t_i]_p. Use the flag formula with omitted ranks S⊆{2,…,r−1}, not [r−2], because these flags were counted in the opposite lattice.",
    "progress_signal": "For d=floor((r−1)/2), form disc_y(y^d G(1/y)). Its degree in m is at most two in rank six and four in rank seven. Exact root isolation followed by an integer-in-interval test either returns a witness (r,p,m) or excludes every m at that prime."
  },
  {
    "idea": "Test disjoint and glued projective geometries with the same subflat counts, emphasizing unequal field sizes and truncation.",
    "why": "Two field sizes can change the relative flag counts on the two sides. The proposed rank-six and rank-seven slices need at most 42 types, even when one side is much denser than the other.",
    "compute": "Let h be the shared vector dimension, a,b the side dimensions outside it, and r the truncation rank. Test (h,a,b,r)=(0,4,4,6), (1,3,3,7), (1,4,4,7), and (2,2,2,6). Take the union of the two projective point sets, with fields q,s independent for h=0, powers of two in a common algebraic closure for h=1, and q=s for h=2. In an upper type (e,i,j), counting shared and two quotient dimensions, the number of lower types (f,k,l) is [e choose f]_q [i choose k]_q [j choose l]_s q^((e−f)k)s^((e−f)l) for componentwise comparable types. Multiply down flags; at a truncated top use (h,a,b) for counts but r for rank.",
    "progress_signal": "Form the reciprocal gamma quadratic in rank six or cubic in rank seven and isolate negative discriminant intervals. The shared-line slice is univariate in q; for unequal fields, fixing q or substituting s=q^k gives an exact univariate test. Report field sizes as well as the negative discriminant."
  },
  {
    "idea": "Combine rank-seven projective truncations with their one-subspace deletions, using deletion dimension zero for the undeleted case.",
    "why": "Deleting all points in a subspace changes only the number of choices for the smallest member of each proper flag. Fixed field size and codimension give an exact test for every ambient dimension at once.",
    "compute": "In F_q^n delete the points of an s-dimensional subspace, 0≤s<n, n≥7, and truncate to rank seven. Write B(a,b)=[a choose b]_q. For nonempty T={t₁<⋯<t_h}⊆[6], use f(T)=(B(n,t₁)−B(s,t₁))∏_{i=2}^h B(n−t_{i−1},t_i−t_{i−1}). Compute G and D=disc_y(y³G(1/y)). At fixed q the flag counts have total degree at most six in Y=q^n and Z=q^s, so D has degree at most 24.",
    "progress_signal": "Set Z=1 for no deletion or Z=Y/q^c for fixed positive codimension c. Isolate the negative intervals in Y and check exactly whether they contain an admissible power q^n. This distinguishes a genuine witness from a negative sign at a non-geometric parameter."
  },
  {
    "idea": "Use a single Dowling recurrence for cyclic group orders m≥3 and the complete-graph case m=1.",
    "why": "Increasing rank is cheap because upper intervals depend only on corank. There is already evidence for the conjecture here: for K₈ the gamma polynomial 5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −5,−1,−1/10,0. Thus the complete-graph search should start at K₉.",
    "compute": "Take the rank-r vector matroid on e_i and e_i−ω^a e_j, i<j, 0≤a<m, for a primitive mth root ω. At m=1 this is M(K_{r+1}). Put B_ij=[z^j]∏_{l=0}^{i−1}(z+1+lm), V_0=1, and V_i=Σ_{j=0}^{i−2} B_ij J_{i−j} V_j. The first-flat chain formula gives H*=Σ_{j=0}^r B_rj V_j. Extract G and use a square-free Sturm count at each candidate.",
    "progress_signal": "At fixed r, isolate sign changes of the Hermite principal minors of the reciprocal gamma polynomial in m, clearing only positive denominators. An integer order and a negative principal minor certify nonreal roots; nonnegative minors on the full integer range exclude that rank. Uniform matroids, including free matroids, need no separate scan: Corollary 6.11 already rules them out."
  },
  {
    "idea": "Restrict the independent-evaluation hyperplane search to the primes not excluded by an exact large-p sign bound.",
    "why": "This differs from a pencil: any seven evaluation normals are independent. It ranks last because the limiting cubic has three distinct negative roots throughout the allowed density range, so only finite-parameter effects can produce a witness.",
    "compute": "In the degree-at-most-six polynomial space over F_p retain projective points nonzero at 0,…,m−1, with p≥11 prime and 7≤m<p. In the opposite lattice use N_j=Σ_{i=0}^j(−1)^i binom(m,i)[7−i choose j−i]_p. Use the pencil entry's flag product and reversed omitted ranks to compute G. With a=m/p, the leading term of p^(−21)G(pz) is c+(4c+1)z+(3c+3)z²+z³, where c=Σ_{i=0}^6(−a)^i/i!.",
    "progress_signal": "The leading values at z=−1 and −1/3 are exactly 1 and −1/27. Bound the lower powers of 1/p in those two evaluations by summing absolute coefficient values for 0≤a≤1. This gives an effective cutoff beyond which the two signs, G(0)>0, and the positive cubic leading coefficient certify three negative roots. Below it, test the exact discriminant for admissible (p,m); the limit is evidence for the conjecture, not a counterexample."
  }
]
