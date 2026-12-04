[
  {
    "idea": "Rebuild the universal-template certificate chain using gate coefficients truncated at the target degree.",
    "why": "This addresses two gaps at once: the reported template reduction lacks an audited build, and the balanced-product argument starts from degree-labelled gates rather than `Computes`. Truncation permits quadratic gate equations without expanding a circuit to its maximum possible degree.",
    "compute": "Prove that if an s-gate output agrees with p through degree d and p.totalDegree ≤ d, then `Computes p (s*(d+1)^2+d)`. At a product gate, layer k needs k+1 products and k additions; summing over k costs exactly (d+1)^2 gates. Retain the layer labels for the homogeneous-output case.",
    "progress_signal": "A clean Lean build connects `Computes` to the labelled decomposition and reconstructs `U_covers`, `P_iff_U_hard`, and the finite-certificate reduction with an axiom audit. This validates the search target; it does not supply certificates for every exponent."
  },
  {
    "idea": "Make the tagged 3-CNF enumerator projection-complete by encoding one ordered verifier parse per accepted record.",
    "why": "One multiplicity-preserving reduction would serve the binomial, affine-form, and matching approaches. The key distinction is that unused parse slots must be fixed, while unused witness bits must remain free.",
    "compute": "First prove a weighted Tseitin lemma: each accepted input has exactly one CNF extension, with a fresh copy bit for each weight occurrence. Then encode parses in padded preorder, distinguishing addition branches even for identical predecessors. Test `(x+y)^2` with Boolean witness y over ℤ: the result must be 2x²+2x+1, and an unused witness must double it.",
    "progress_signal": "A polynomial-size encoding with a proved weight-preserving bijection and variable-or-constant projection onto the audited universal family. Polynomial circuits for the tagged enumerator over one field would then suffice for `answer_notP`."
  },
  {
    "idea": "Compress a fixed-budget layout test to h+1 generic evaluations for h scalar parameters.",
    "why": "This can replace a large coefficient system by gate evaluations without assuming the parameters are fixed before the probes. It is an exact algebraically closed field test, not a probabilistic identity check.",
    "compute": "For layout discrepancy q(c,x) in v≥1 input variables, restrict to c with q(c,·) nonzero. The incidence set of parameters and h+1 vanishing probes has dimension at most h+(h+1)(v−1), strictly below (h+1)v. Intersect the resulting good open sets across the finitely many layouts. Check sharpness with ∏ᵢ(X−cᵢ), which can vanish at any h probes.",
    "progress_signal": "A theorem giving one shared tuple of s+1 probes for every layout of budget s over a fixed algebraic closure, with exact-fit equivalence. No small-coordinate or characteristic-uniform bound is assumed."
  },
  {
    "idea": "Encode balanced-product complexity as the minimum total rank over all coefficient representations.",
    "why": "Unlike a fixed flattening, this formulation allows different degree splits and cancellation. Rank constraints can be imposed by minors without dividing by two.",
    "compute": "Introduce one matrix per balanced split i+(d−i), and sum entries with the same resulting monomial across all matrices. Prove by rank factorization that minimum total rank equals minimum product count. Test the quartic `abcd+efgh`: two products suffice, and rank one is impossible over any field because the polynomial is primitive and linear in a with coprime coefficients.",
    "progress_signal": "A field-independent rank-budget equivalence and a quartic certificate that works in characteristic two. A stronger calibration is exact rank h for h disjoint quartic monomials: their gradient-zero locus has codimension 2h, whereas t products put the common zero locus of 2t factors inside it."
  },
  {
    "idea": "Test mixed balanced cuts on tensors with logarithmically many variable blocks.",
    "why": "For k=O(log n) blocks, tracking set-multilinear components costs only polynomial overhead. Edge-label tensors and Reed–Solomon evaluation tensors are therefore candidates for unrestricted lower bounds, but only if the bound allows each product to choose its own cut.",
    "compute": "Prove the O(s·3^k) conversion using product components indexed by pairs A⊆S. For a first mixed-cut test, split K₄ into spanning paths 1–2–3–4 and 3–1–4–2. Retain vertex labels constant on incident edges of each path color. Verify that the restricted binary edge-label tensor is the four-way diagonal of size four.",
    "progress_signal": "A four-product lower bound valid even when the three balanced cuts are mixed, plus a proved conversion from `Computes`. The asymptotic milestone is a superpolynomial mixed-cut bound, not a larger rank at each cut separately."
  },
  {
    "idea": "Encode tagged SAT as one coefficient of a product of binomials with fixed integer exponents.",
    "why": "This isolates a narrower extraction problem than taking a coefficient of an arbitrary circuit. The identity can be checked independently of parse completeness and with clause selectors still formal.",
    "compute": "Use base 16 with one digit per variable and clause. Each truth-choice item contributes 1 to its variable digit and its satisfied-literal occurrence counts to clause digits; weight the true item by zᵢ. At clause place D add `(1+T^D)(1+T^(2D))(1+(1−sⱼ)T^(4D))`. Target variable digits 1 and clause digits 4. Every digit is at most 10, and each assignment has unique slack.",
    "progress_signal": "An identity over ℤ[s,z] in which precisely the falsified clauses contribute factors 1−sⱼ, including for repeated literals. After the tagged-SAT reduction, the missing operation is a polynomial-cost extractor, not construction of the packed product."
  },
  {
    "idea": "Reduce tagged clauses to affine witness forms over F₈, then test a Pfaffian summation for boundedly many even fibers.",
    "why": "The clause reduction is directly checkable. The Pfaffian step offers an exact tractable case without claiming that all resulting products satisfy its parity bound.",
    "compute": "For an F₂-basis b₁,b₂,b₃, show that the three Frobenius twists of L=Σ bⱼℓⱼ multiply to the clause indicator on Boolean literals. Multiply by tag factors 1+(zᵢ−1)eᵢ. Separately prove the odd-fiber Pfaffian identity: join marker i to row u with weight aᵤᵢ and rows u,v with weight Σᵢaᵤᵢaᵥᵢ. A fiber of odd size k contributes multiplicity k!!, hence one in characteristic two.",
    "progress_signal": "An assignment-wise clause identity and an exact Pfaffian formula after anchoring the least row of each positive even fiber. With r+1 rows and r used colors, every term must have exactly one anchor. Unrestricted anchor summation remains open."
  },
  {
    "idea": "Construct a linear-in-placeholder VNP refutation for explicit unsatisfiable CNFs.",
    "why": "This gives an independent lower-bound target with a short integral correctness proof. It requires a gate-count lower bound for refutations, not merely a degree or monomial-count bound.",
    "compute": "For clauses with distinct variables, assign each Boolean assignment e to its first falsified clause j. Its indicator δₑ contains the falsification product qⱼ. Define H by summing uⱼ times the remaining indicator factors. Prove H(x,q(x))=Σₑδₑ(x)=1 in ℤ[x], and implement first-clause selection by polynomial-size prefix tests.",
    "progress_signal": "A Lean VNP witness and exact substitution identity without Boolean quotient axioms. For `answer_P`, the outstanding step is a superpolynomial unrestricted refutation lower bound over every field."
  },
  {
    "idea": "Reduce directed Hamiltonian cycles in characteristic two to a complementary-minor sum with one marked cofactor.",
    "why": "A single marked entry avoids the logged exponential obstruction for fixed evaluations of many insertion tags. The remaining summation has a precise constraint: the unmarked row and column complements must coincide.",
    "compute": "Replace each vertex i by a symmetric path aᵢ–bᵢ–cᵢ with unit edges and join cᵢ to aⱼ with weight Xᵢⱼ. For n≥2 prove `H(A+tE_{a₀,b₀})=tH(X)` over F₂ by pairing the two orientations. Root the complementary-minor formula at the marked row and expand along that row to identify the coefficient of t.",
    "progress_signal": "An exact projection and marked-cofactor identity. A polynomial circuit for that sum would compute the directed candidate; a characteristic-two completeness proof would still be needed to infer collapse."
  },
  {
    "idea": "Identify weighted three-dimensional perfect matching with one coefficient of a determinant pencil over F₂.",
    "why": "This gives a low-cost test of a restricted extraction target. Neither a small determinant circuit nor the coefficient identity itself gives a circuit for the matching polynomial.",
    "compute": "Expand `[T^(2^m−1)] det(Σ_{k<m} T^(2^k)A_k)`. Each term selects exactly m powers of two. Any carry reduces binary digit count, so reaching a target with m set bits forces every power to occur once. At m=3 the result must have 36 distinct formal monomials.",
    "progress_signal": "A Lean coefficient identity for all m. The two remaining tests are a multiplicity-preserving tagged-SAT projection to these matchings and a polynomial-cost extractor for this pencil."
  }
]
