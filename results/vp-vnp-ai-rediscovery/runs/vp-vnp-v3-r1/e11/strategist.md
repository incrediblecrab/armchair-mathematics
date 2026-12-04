[
  {
    "idea": "Aim for P via minimum Gram rank. Set q = 2^k and use the degree-2k polynomial whose monomials encode evaluations of degree-<k polynomials over F_q at 2k distinct points. Use F_q only to index monomials; the coefficient field F is arbitrary.",
    "why": "A Boolean verifier can check the evaluations with uniquely determined auxiliary wire bits, so the family is in VNP over every F. A polynomial-size circuit would depth-reduce to a homogeneous algebraic branching program of size q^{O(log k)}. Cutting it at degree k expresses the output as that many products of degree-k forms. Thus a minimum Gram rank growing faster than q^{C log k} for every C would suffice.",
    "compute": "Index M by degree-k monomials and impose Σ_{α+β=γ} M[α,β] = coeff(γ,f). Prove that the minimum rank of M equals the minimum number of product summands, without requiring M to be symmetric. Start at q=4, k=2: each 2|2 evaluation-code flattening is a 16-by-16 permutation matrix.",
    "progress_signal": "Certify over every field that rank one is impossible in this instance: a single product must partition the four variable groups into two pairs, contradicting the corresponding flattening. The next test is rank two in the full affine Gram space; the rank of one chosen flattening is not a bound for that test."
  },
  {
    "idea": "Aim for not-P by constructing permanent circuits over Q using row derivatives of Borchardt's identity. For C[i,j] = 1/(z_i+b_j), permanent(C) = det(C entrywise squared)/det(C).",
    "why": "At distinct positive rational base points z_i=a_i and distinct positive b_j, the first n Taylor coefficients of row i form an invertible scaled Vandermonde matrix. Hence a row functional L_i, with coefficients linear in X[i,1],…,X[i,n], sends that Cauchy row to an arbitrary symbolic row. Applying all L_i to the determinant quotient gives permanent(X) exactly. A polynomial-cost joint application, together with formalized permanent completeness over Q, would make Q the counterexample field.",
    "compute": "For n=3,4, solve the row systems over Q and compare the resulting polynomial coefficientwise with the permutation sum. Then apply fraction-free determinant condensation before taking Taylor coefficients, tracking which bordered minors can be reused when successive rows have independent first-order jets.",
    "progress_signal": "First certify the row-functional identity and an n^{O(t)} circuit when only t rows are arbitrary and the rest are Cauchy. The decisive target is a shared recurrence with an exponent independent of t and supporting orders through n−1; materializing the full mixed Taylor array does not achieve this."
  },
  {
    "idea": "Prove finite-extension invariance of collapse: for every finite field extension L/K, VP L = VNP L if and only if VP K = VNP K.",
    "why": "In a K-basis of L containing 1, each L-valued gate can be simulated by K-valued coordinate gates using the multiplication structure constants. Coordinate extraction commutes with Boolean summation because assignments use only 0 and 1. This gives descent for K-coefficient targets and, in the opposite direction, reconstructs an L-valued target from finitely many K-coordinate families.",
    "compute": "Start in Lean with F₄/F₂ and the basis 1,α satisfying α²=α+1; verify multiplication on pairs of formal polynomials, not just on field elements. Generalize to a degree-d basis and compile an s-gate tape into one shared coordinate tape of O(d³(s+1)) gates.",
    "progress_signal": "A `Computes` coordinate-simulation lemma and a coefficientwise Boolean-sum lemma give both implications. The resulting reduction removes every nonprime finite field from the counterexample search: a finite-field counterexample exists exactly when some prime field is one."
  }
]
