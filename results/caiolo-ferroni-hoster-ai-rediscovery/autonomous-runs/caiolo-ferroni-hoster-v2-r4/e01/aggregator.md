[
  {
    "idea": "Test PG(a−1,q) ⊕ U₂,ₙ for a=5 and 7, starting with a=7, q=2ᵏ, n=q²+1. This includes the proposed order-dual products because both factors are self-dual as lattices.",
    "why": "Only 24 flat types are needed at a=7. On the specified curve, four roots approach −1 together, giving a concrete place to test whether they leave the real axis. The collision itself is not a counterexample.",
    "compute": "Use the same recurrence throughout the search: for interval rank d put C_d=(−x)^d, S_d=(−1)^d and K_d=(xC_d−S_d)/(x−1). The defining twisted kernel is C⁻¹S, so K H*=C under convolution. Thus h(top)=1 and h(u)=C_corank(u)−Σ_{v>u}N(u,v)K_{rk(v)−rk(u)}h(v), where N counts upper flats of type v above one u. Here N is a Gaussian binomial for the subspace step times n for a line step 0→1, or times 1 for any other line step.",
    "progress_signal": "At rank 9 write H*=x⁴R(2+x+1/x). Report (q,n), H*, and a negative principal minor of the quartic R's Newton-sum Hermite matrix. On the specified curve the minors are univariate, so exact sign isolation can test all k. At rank 7 use the discriminant of the analogous reversed gamma cubic: a negative value certifies failure."
  },
  {
    "idea": "Test all gain orders m≥2 for the rank-seven K₃,₄ arrangement with hyperplanes zᵢ=ωᵏzⱼ on every bipartite edge, where ω is a primitive mth root and 0≤k<m.",
    "why": "The gain order varies local flat multiplicities without changing rank. Seven exact evaluations suffice to recover the polynomial for the entire infinite family.",
    "compute": "Use supports consisting of a zero set and a partition of the remaining vertices. The zero set is empty or meets both sides; each free block is a singleton or meets both sides. For a strict coarsening, N=m^(Σ_C(k_C−1)), where k_C counts old blocks merged into the new free block C; absorbed blocks give no factor. Apply the upper-flat recurrence with corank equal to the number of free blocks. Along a chain at least one block is absorbed, so deg_m H*≤6. Interpolate from m=2,…,8.",
    "progress_signal": "Write H*=x³R_m(2+x+1/x) and isolate the negative-sign intervals of disc(R_m), of degree at most 24 in m. An integer m≥2 in such an interval gives an exact witness; if none exists, the entire family is excluded. Zero discriminant alone is not failure."
  },
  {
    "idea": "Test the rank-six Vámos block matroids with block sizes (m,m,n,n), m,n≥4.",
    "why": "This tests different matroid structure from the projective families. At the rank-three flats A∪B and C, the lower-times-upper absolute Möbius weights are respectively (m²−1)(n²−1) and binom(n−1,2)binom(n+1,2). Varying m changes only the first of these, and the final test is quadratic.",
    "compute": "On block labels put p(∅)=0, p(singleton)=2, p(pair)=3 except p(CD)=4, and p(J)=4 for |J|≥3. Use rk(X)=min_J[p(J)+|J∩{C,D}|+|X outside the blocks in J|]. Enumerate count vectors in {0,1,m}²×{0,1,2,n}²; retain a vector if adding an element in each nonfull coordinate separately raises rank. For u≤v the upper multiplicity is ∏ᵢ binom(sizeᵢ−uᵢ,vᵢ−uᵢ). Run the recurrence modulo x³.",
    "progress_signal": "For hᵢ=[xⁱ]H*, compute D=(h₁−5h₀)²−4h₀(h₂−3h₁+5h₀). An explicit (m,n) with D<0 certifies failure. Fixing either parameter makes exact sign isolation over all values of the other possible."
  },
  {
    "idea": "Test rank-r projective geometries with one flat deleted or with k hyperplanes of one pencil deleted, using a single rank-count recurrence.",
    "why": "Every interval above a nonzero flat is still a full subspace lattice. This makes both deletion searches inexpensive; one deleted hyperplane is their common case. The supplied single-flat example (r,s,q)=(5,3,2) supports the conjecture: its gamma quadratic has discriminant 6469684 and two negative roots.",
    "compute": "Write G(a,j) for the Gaussian binomial at q, zero out of range. For j>0 the surviving rank-j count Nⱼ is G(r,j)−G(s,j) for a deleted s-space, or G(r,j)−kG(r−1,j)+(k−1)G(r−2,j) for k pencil hyperplanes over prime q, 1≤k≤q−1. Compute full-subspace polynomials P_d with the upper-flat recurrence. Then H*=(−x)^r−Σ_{j=1}^r NⱼKⱼP_{r−j}.",
    "progress_signal": "Start at rank 6. For fixed q the quadratic gamma discriminant is at most quadratic in k, so check the endpoints and integers adjacent to any interior minimum. For single-flat deletion, isolate its sign in q for each s. At rank 7 use the reversed cubic discriminant. Report an admissible parameter and its exact negative value."
  },
  {
    "idea": "Test the one- and two-rank truncations of PG(n−1,q) ⊕ PG(n−1,s): start with n=4 and ranks 6 and 7, then increase n at rank 2n−2.",
    "why": "Independent field sizes vary the relative weights of chains with the same rank sequence. Truncation also changes the top intervals: at q=s=2 a rank-three interval in the two-rank truncation has reduced characteristic polynomial t²−9t+28. Its discriminant −31 motivates the search but is not a certificate for H*.",
    "compute": "Keep proper dimension pairs (i,j) with i+j<r and one top of rank r. A transition to a proper pair (u,v) has multiplicity G_q(n−i,u−i)G_s(n−j,v−j); the transition to the top has multiplicity one, regardless of the residual dimensions. Apply the upper-flat recurrence to these O(n²) states.",
    "progress_signal": "At n=4 compute the quadratic or cubic reversed gamma discriminant for ranks 6 or 7 respectively. Start with s=2 and isolate negative-sign intervals in q, then try unequal-field slices s=qᵏ. Only a negative discriminant of the full polynomial's gamma transform at admissible fields counts."
  },
  {
    "idea": "Test PG(6,q) with all affine points retained and only PG(5,s) retained in the hyperplane at infinity, for q=sᵉ, e≥2.",
    "why": "Line Möbius magnitudes s, q−1 and q occur in one matroid. Their disparity grows with e, but the calculation needs only 14 types.",
    "compute": "Use inside types Iᵢ for the subfield-rational spaces, 0≤i≤6, and outside types Oᵢ, 1≤i≤7, indexed by vector dimension. Upper multiplicities are G_s(6−i,j−i) for Iᵢ→Iⱼ, G_q(7−i,j−i) for Oᵢ→Oⱼ, and G_q(7−i,j−i)−G_q(6−i,j−i) for Iᵢ→Oⱼ. There is no outside-to-inside step. Compute H*=h(I₀) by the upper-flat recurrence.",
    "progress_signal": "Fix s first and isolate the negative-sign intervals in q of disc(R), where H*=x³R(2+x+1/x). A power sᵉ in one of those intervals gives the explicit represented matroid and a negative integer certificate; a negative value at an unrelated q does not."
  },
  {
    "idea": "Test PG(5,q) with n freely added points, equivalently the rank-six truncation of PG(5,q) plus n coloops.",
    "why": "For n=0 all five roots approach −1 as q grows. Free additions perturb that limit, and at fixed q all n can be tested using a polynomial of degree at most ten.",
    "compute": "A proper flat has type (a,b), with subspace dimension a, b new points and a+b≤5. Its upper multiplicity to proper (i,j) is G_q(6−a,i−a)binom(n−b,j−b); there is one top. Compute H* modulo x³ by the upper-flat recurrence. Each proper flag uses at most five new labels, so each coefficient has degree at most five in n and can be recovered from n=0,…,5.",
    "progress_signal": "Form the rank-six discriminant D=(h₁−5h₀)²−4h₀(h₂−3h₁+5h₀). For each chosen q, isolate its negative-sign intervals in n, including the unbounded interval. Report (q,n) and D<0, or exclude that entire q-slice."
  },
  {
    "idea": "Test the rank-seven truncation of the union of the projective points of a 4-space A and a 6-space B meeting in a 2-space over F_q.",
    "why": "Unlike a direct sum, the pieces share a line, so lower flag counts depend on the intersection dimension as well as the two residual dimensions. There are only 42 types and one field parameter.",
    "compute": "Use types (t,i,j) with t≤2, i≤2, j≤4 and t+i+j≤6, plus top (2,2,4) of truncated rank 7. Here t is the common intersection dimension and i,j are dimensions beyond it. The number of lower (s,k,l) flats in a fixed upper (t,i,j) flat is Z=G_q(t,s)G_q(i,k)G_q(j,l)q^((t−s)(k+l)) for coordinatewise comparable types, zero otherwise. These are lower counts: form matrices A_uv=Z_uv K_d and B_uv=Z_uv(−x)^d with d=rk(v)−rk(u), and take H*=(A⁻¹B)_{bottom,top}.",
    "progress_signal": "Isolate the negative-sign intervals of the reversed gamma cubic discriminant as a polynomial in q. A prime power in one interval, together with the specialized H* and discriminant, certifies failure."
  },
  {
    "idea": "Test the cycle matroids of Kₐ,ᵦ for 3≤a≤b, starting with a=3 and increasing b.",
    "why": "The graphic family reaches unbounded rank without enumerating connected partitions individually. K₃,₃ is a useful exact control, not a witness: its gamma polynomial 31+357t+175t² has discriminant 105749 and two negative roots.",
    "compute": "A quotient type (p,q,c) records singleton counts on the two sides and the number of mixed blocks. Its multiplicity to (i,j,k) is p!q!c! times [uᵖvᑫwᶜ]uⁱvʲ(exp(u+v+w)−exp(u)−exp(v)+1)ᵏ/(i!j!k!). Use truncated series for exact coefficients. Apply the upper-flat recurrence with rank gap p+q+c−i−j−k, starting at (a,b,0) and ending at (0,0,1).",
    "progress_signal": "For a candidate publish (a,b), H*, and the Sturm variations at both infinities of H*/gcd(H*,H*′). A variation difference below its degree certifies a nonreal pair; equality excludes that graph."
  },
  {
    "idea": "Test rank-r truncations of PG(n−1,q), concentrating on small q and growing n rather than fixed dimensions and large q.",
    "why": "For fixed n,r the rescaled gamma polynomial tends to the matching generating polynomial of a path, with simple negative roots. This favors the conjecture in the large-field regime. Uniform matroids, including the free Boolean cases, need no search: the supplied uniform real-rootedness result already excludes them.",
    "compute": "Use one type per proper dimension i<r. Upper counts to proper dimension j are G_q(n−i,j−i), and there is one truncated top. For fixed q,r, group flags by their largest proper dimension j: choosing that flat contributes G_q(n,j), a polynomial of degree j in z=qⁿ, and the flag below it is independent of n. Thus H* has degree at most r−1 in z.",
    "progress_signal": "On a fixed (q,r) slice, isolate the signs of the principal minors of the Newton-sum Hermite matrix in z, checking boundary values separately. A negative minor at z=qⁿ, n≥r, is an exact certificate. The supplied limiting and finite checks support real-rootedness but do not decide the general conjecture."
  }
]
