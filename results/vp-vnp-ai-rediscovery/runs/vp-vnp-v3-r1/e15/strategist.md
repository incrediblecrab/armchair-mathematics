[
  {
    "idea": "Toward P: turn a hypothetical collapse over F into small arithmetic circuits that decide 3-SAT on Boolean inputs by testing whether an output vector is nonzero.",
    "why": "Give each possible clause C an enable bit z_C. Use the verifier q = ∏_C(1 − z_C·bad_C(y)) · ∏_i(1 − y_i + y_i x_i), where bad_C indicates the unique falsifying pattern. At Boolean z, its witness sum contains one distinct squarefree monomial per satisfying assignment. Thus satisfiability is detected without counting modulo the characteristic.",
    "compute": "First prove the coefficient identity in Lean. Then substitute x_i = T^(2^i), indexing from zero. For N clause switches and n assignment bits, the product of the nonzero fingerprints over all switch settings has degree < 2^(N+n). Hence one T works simultaneously for every instance: take it in F if F is infinite, or in an extension of degree N+n+1 otherwise. Simulate extension gates in basis coordinates.",
    "progress_signal": "A field-by-field implication: a polynomial VP bound for this one tagged family gives polynomial-size arithmetic circuits for 3-SAT with a final nonzero test. A lower bound against that decision model over every F would prove P; the reduction itself does not assume such a lower bound."
  },
  {
    "idea": "Toward not-P: construct a compiler over F₂ that routes the verifier's values to the zero assignment using succinct flows on the Boolean cube.",
    "why": "Seek polynomially many translations b_i and polynomial-size circuits H_i such that q(x,y) = Σ_i(H_i(x,y) + H_i(x,y+b_i)) at every nonzero Boolean y, as polynomials in x. Each translated pair sums to zero over the cube. The desired output circuit is therefore q(x,0) + Σ_i(H_i(x,0) + H_i(x,b_i)). Unlike an exact cut, a flow may change every assignment value.",
    "compute": "Prove the readout identity first. Then construct flows for q = ∏_i(x_i+z_i), z=Ay, with arbitrary invertible binary A: telescope q + ∏_i(1+z_i) into terms u_i independent of z_i, and take H_i=z_i u_i and b_i=A⁻¹e_i. The second product is supported only at the origin. For a converse benchmark, route along the tree that clears the lowest set bit; each edge flow is a prefix-subcube sum, hence a VNP target itself.",
    "progress_signal": "A Lean readout lemma and explicit polynomial-size flows for dense changes of witness coordinates. The missing construction is precise: produce such flows with one polynomial size bound for arbitrary verifiers. That would give VP(F₂)=VNP(F₂), the field equality needed for answer_notP."
  },
  {
    "idea": "Test a determinantal compiler in characteristic two for products of affine witness forms, parameterized by the excess of factors over bits rather than by tape width.",
    "why": "For r factors ∏_i(c_i+Σ_j a_ij y_j) on r bits, Boolean summation retains exactly the bijections, giving det(a), even with coefficients polynomial in x. This class also encodes nonlinear constraints: over F₈, choose three F₂-independent coefficients and an affine form L vanishing at a prescribed three-bit pattern. Then L^7 is exactly the indicator forbidding that pattern.",
    "compute": "Prove the first excess case, r+1 factors. The answer is Σ_i c_i det(A with row i deleted) + Σ_{i<k,j} a_ij a_kj det(A with rows i,k and column j deleted). The two terms distinguish choosing one constant from using one witness twice. Check the identity with symbolic coefficients, not only Boolean coefficient values.",
    "progress_signal": "A verified excess-one formula that applies even to dense coefficient matrices. For fixed excess t, enumerate constant rows and collision blocks and use a determinant for the remaining bijection, giving r^O(t+1) gates beyond coefficient construction. The F₈ clause gadget supplies concrete unbounded-excess instances on which to test whether those minor sums can themselves be compressed."
  }
]
