[
  {
    "idea": "Truncate V₈ ⊕ U₄,ₙ to rank seven, starting with n=4,5,6,7.",
    "why": "Four exact evaluations decide the entire unbounded family. The Vámos factor supplies nonuniform intervals, and the truncation makes their relative flag weights depend on n.",
    "compute": "Use the Vámos matroid on pairs A,B,C,D whose bases are all four-subsets except AB, AC, AD, BC, BD (pair unions). Proper flats of the truncation are pairs of flats of total rank at most six. For this and the flag computations below, let f(T) count flags on proper ranks T, β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T), and γⱼ=Σ_S β([r−1]∖S) over nonconsecutive j-subsets S of [r−2]. Theorem 4.9 gives H*(x)=(1+x)^(r−1)Γ(x/(1+x)²), Γ(t)=Σγⱼtʲ. Interpolate each γⱼ from the four evaluations: the largest proper uniform flat in a flag uses at most three labels, and the full uniform flat is unique.",
    "progress_signal": "Isolate the negative intervals of discₜ Γ, of degree at most 12 in n, and check degree drops separately. An integer n≥4 with an exact cubic Γ and negative discriminant certifies failure; no such integer after the lower-degree checks excludes the whole family."
  },
  {
    "idea": "Target a root collision with PG(6,q) ⊕ U₂,ₘ, m≥3; escalate to PG(8,2ᵏ) ⊕ V₈ only after the cheaper search.",
    "why": "For fixed m, the normalized gamma polynomial of the first family tends to (m−1)+(13m−6)t+15mt² as q grows. The limiting dual Chow polynomial therefore has a fourfold zero at −1. This identifies roots to test for nonreal splitting, rather than treating a limiting collision as a counterexample.",
    "compute": "For a flat F of the small factor, put u(G,F)=|μ(G,F)| and W_d=x+⋯+x^(d−1). Below a product flat of type (a,F), compute D(a,F)=q^binom(a,2)u(0,F)+Σ [a choose b]_q q^binom(a−b,2)u(G,F)D(b,G)W_d, summing over b≤a, G≤F and d=a−b+rk(F)−rk(G)≥2. Brackets are Gaussian binomials. The line factor needs only 24 rank-pair states and gives a quartic Γ affine in m. The same recurrence uses 790 states for the Vámos escalation.",
    "progress_signal": "At fixed q, isolate the quartic's discriminant and degree-change boundaries in m; use Sturm counts, not just the discriminant sign. Report an admissible parameter, Γ, and endpoint variations with V(−∞)−V(0)<deg(Γ/gcd(Γ,Γ′)), using the square-free part for the count."
  },
  {
    "idea": "Truncate the cycle matroid of K₄,ₙ to rank seven, n≥6.",
    "why": "Seven small evaluations decide every n. A rank-six star uses six right vertices, whereas a rank-six K₄,₃ uses only three, so n changes the relative weights of genuinely different lower intervals.",
    "compute": "Group proper flats by their multiset of nontrivial complete bipartite block sizes (aᵢ,bᵢ), with Σ(aᵢ+bᵢ−1)≤6. Count flags below one representative by refining its blocks into smaller bipartite blocks and singletons. Its multiplicity is (4)_A(n)_B divided by ∏ᵢ(aᵢ!bᵢ!)∏_{a,b}m_{a,b}!, where A=Σaᵢ, B=Σbᵢ, m counts repeated sizes, and parentheses denote falling factorials. Since B≤6, interpolate Γ from n=6,…,12.",
    "progress_signal": "The cubic discriminant has degree at most 24 in n. Exact root isolation and integer interval checks give either a failing n with its Γ and discriminant, or a family-wide exclusion after checking any degree drops."
  },
  {
    "idea": "Truncate PG(3,q) ⊕ PG(3,s) to rank seven; test s=q² before varying the two prime powers independently.",
    "why": "The q² proposal is a slice of the two-field proposal, not a separate search. It introduces unequal field scales while retaining only 22 proper-flat types and one variable for the first sign test.",
    "compute": "Count flags downward from (4,4), visiting proper types (i,j) with i+j≤6. A parent (a,b) contains [a choose i]_q[b choose j]_s flats of type (i,j). Form the cubic Γ from those flag counts. Its coefficients have bidegree at most (6,6): in either component the degree of a Gaussian flag count is at most that of a complete flag in dimension four.",
    "progress_signal": "On s=q², the discriminant has degree at most 72 in q. Isolate its negative intervals and test for prime powers, with separate checks at degree drops. If that slice passes, fixing q and isolating in s tests an entire asymmetric row."
  },
  {
    "idea": "Test the rank-six truncation of U₅,ₐ ⊕ Uᵦ,ᵦ, for a≥6 and b≥2.",
    "why": "This is the cheapest nonuniform modification proposed: just one class of coatoms changes, and 32 explicit flag counts suffice. Unlike a global Boolean truncation, it is not already covered by the uniform-matroid result.",
    "compute": "Let C_m(T) count subset flags on ranks T in an m-set: for sorted T multiply binom(tᵢ₊₁,tᵢ), appending m, with empty product one. If 5∉T, use f(T)=C_{a+b}(T). If 5∈T, put V=T∖{5} and use f(T)=(binom(a+b,5)−binom(a,5))C₅(V)+Cₐ(V). The second term counts flags ending at the single exceptional coatom.",
    "progress_signal": "Compute Δ=γ₁²−4γ₀γ₂, of total degree at most ten in a,b. An admissible integer pair with Δ<0 and its three exact gamma coefficients certifies failure. Fixing either parameter permits an exact sign test on the other's entire integer range."
  },
  {
    "idea": "In PG(6,q), delete the points of W except for those of S, for coordinate subspaces S⊂W of dimensions 1≤s<w≤6.",
    "why": "There are only 15 dimension pairs, each giving a univariate test covering all field sizes. Flats contained in S and flats extending outside W have different interval structures.",
    "compute": "In a parent of vector rank r with marked dimensions w,s, classify a subspace U by (d,i,j)=(dim U,dim(U∩W),dim(U∩S)). Retain i<d or d=i=j. Its multiplicity is [s choose j]_q[w−s choose i−j]_q[r−w choose d−i]_q q^((s−j)(i−j)+(w−i)(d−i)). Descend recursively to count flags: the lower interval is full projective geometry if d=i=j, and otherwise is the same deletion construction with parameters (d,i,j). Start at r=7.",
    "progress_signal": "For each dimension pair isolate the sign intervals of the cubic discriminant in q. A prime power in a negative interval gives a certificate on specialization; checking degree drops as well can exclude all 15 shapes without a field-size cutoff."
  },
  {
    "idea": "Freely enlarge one line of PG(5,q) by m≥1 points.",
    "why": "Only flags passing through the modified geometry change. The gamma coefficients are affine in the unrestricted parameter m, making the counterexample test at most quadratic in m for every q.",
    "compute": "Adjoin [e₁+tⁱe₂], 1≤i≤m, to the rational points over F_q(t). In a modified parent of vector rank s, rational j-spaces containing the marked line number [s−2 choose j−2]_q and inherit the modification. The other [s choose j]_q−[s−2 choose j−2]_q rational spaces are unchanged. Flats containing exactly one new point and a disjoint rational j-space number m q^(2j)[s−2 choose j]_q; their restrictions are a rank-j geometry plus a coloop. Use these counts downward for proper flags, taking out-of-range binomials as zero. A flag can enter the one-new-point class only once from a modified parent.",
    "progress_signal": "Solve γ₁²−4γ₀γ₂<0 exactly for integers m≥1 at each prime power q. Report q,m and the specialized quadratic Γ, rather than a numerical splitting of roots near −1."
  },
  {
    "idea": "Restrict PG(5,q) to k hyperplanes of one pencil, for prime q and 2≤k≤q.",
    "why": "Every flag count is affine in k. For a fixed prime, at most four integer parameter values need testing, regardless of the size of the geometry.",
    "compute": "Use the hyperplanes v₁+jv₂=0, 0≤j<k. For proper ranks T, sort {6−t:t∈T} between endpoints 0=d₀<⋯<dₗ=6 and put gᵢ=dᵢ−dᵢ₋₁. Set p=Σᵢ q^(2dᵢ₋₁)[gᵢ choose 2]_q/[6 choose 2]_q. This is the fraction of annihilator flags whose intersection with the pencil's defining plane jumps from zero to the whole plane. Every other flag encounters exactly one line, marked with probability k/(q+1). Thus f(T) is the Gaussian multinomial on the gaps times p+(1−p)k/(q+1).",
    "progress_signal": "Minimize Δ=γ₁²−4γ₀γ₂ in k exactly: test 2,q and the adjacent integers at an interior quadratic minimum, if present. A negative minimum supplies q,k and an exact discriminant; a nonnegative one excludes that entire prime."
  },
  {
    "idea": "Truncate three rational pencils sharing a rank-two flat to rank seven, with independent sizes n₁,n₂,n₃≥2.",
    "why": "Acquiring one shared direction closes occupied lines of just one color; acquiring two closes all three colors. This produces asymmetric flag weights, yet 27 evaluations recover the full three-parameter gamma polynomial.",
    "compute": "Take w₁=u,w₂=v,w₃=u+v in a plane, include those three vectors, and include e_{c,i}+jw_c for i=1,2 and 1≤j≤n_c, with six independent complementary e's. A proper flat has type (D,k), where D is zero, a marked direction, or the plane, and k_c counts occupied lines of color c. Its rank is dim D+Σk_c. For nested types the extension count is ∏_c binom(2−k_c,k′_c−k_c)n_c^((k′_c−k_c)·1[w_c∉D′]); otherwise it is zero. Count flags and interpolate Γ on {2,3,4}³: each color contributes degree at most two because each line first enters a flag only once.",
    "progress_signal": "Fix two sizes and isolate the cubic discriminant's negative intervals in the third; its degree there is at most eight. An integer in such an interval gives an explicitly represented matroid and a short exact certificate."
  },
  {
    "idea": "Truncate two projective geometries sharing a line to rank six; start with complementary dimensions (m,n)=(2,3).",
    "why": "The proposed (2,3) construction is a slice of the general glued family. It gives a low-cost whole-field test before opening two further parameters that change the balance of mixed and internal lines.",
    "compute": "Use all projective points in (W⊕A)∪(W⊕B), with dimensions 2,m,n and m,n≥2. Count flags downward from (2,m,n). In a parent of type (d,a,b), the number of subflats with shared dimension c and complementary dimensions i,j is [d choose c]_q[a choose i]_q[b choose j]_q q^((d−c)(i+j)). Retain proper ranks c+i+j≤5. Form the quadratic Γ from the resulting flags.",
    "progress_signal": "First isolate negative intervals of Δ(q) for (2,3) and test for prime powers. For fixed q only the initial downward step depends on m,n, so Δ has total degree at most ten in qᵐ,qⁿ; fixing n permits an exact interval test for powers qᵐ."
  },
  {
    "idea": "Lift an n-point conic arc over a projective plane to rank six, for primes q≥5 and 4≤n≤q.",
    "why": "The interval above the plane is U₃,ₙ and already has a reduced characteristic polynomial with nonreal roots. That is not evidence of failure by itself, but the dual Chow test needs only 16 flat types.",
    "compute": "In W⊕F_q³, dim W=3, take all points of W and all [(w,1,t,t²)] for w∈W and t=0,…,n−1. A type (a,j) records intersection dimension with W and projection rank. From (a,j) to a coordinatewise larger (b,k), the extension count is [3−a choose b−a]_q q^((3−b)(k−j)) times binom(n−j,k−j) for k<3, or times one for k=3. Multiply extension counts along rank selections to obtain flags and Γ. The n-dependent choices stop at projection rank two.",
    "progress_signal": "At each q, Δ=γ₁²−4γ₀γ₂ has degree at most four in n. Isolate its negative intervals and intersect with the admissible integers; require the specialized Γ and negative Δ, not the characteristic polynomial of the interval."
  },
  {
    "idea": "Use one increasing-rank recurrence for the homogeneous searches: M(Kₙ) from n=9 onward, and PG(r−1,q) at small q with growing r.",
    "why": "These are inexpensive baselines but lower-priority counterexample targets. K₈ already passes an exact test, and at each fixed projective rank the rescaled limiting gamma polynomial has simple negative zeros, so sufficiently large q cannot fail there.",
    "compute": "Index by residual rank b. The total absolute Möbius weight for moving to residual rank k is w(b,k)=c(b+1,k+1) for complete graphs (unsigned Stirling numbers of the first kind), or [b choose k]_q q^binom(b−k,2) for projective geometries. With W₁=0 and W_d=x+⋯+x^(d−1), set T₀=1, T_b=Σ_{k<b}w(b,k)W_{b−k}T_k, and H_b=Σ_{k≤b}w(b,k)T_k. This groups the paper's Möbius-weighted chain formula without enumerating partitions or subspaces.",
    "progress_signal": "For K₈, Γ=5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −5,−1,−1/4,0, certifying three negative gamma roots. This supports, but does not settle, the conjecture. For a new case require the parameter, exact Γ, and a square-free Sturm count below its degree; none of the supplied proposals gives such a failure."
  }
]
