{
  "action": "deepen",
  "reason": "Finish the positive-weight lift criterion by proving one lemma that handles both Jacobian cases. This targets a conditional result for all n, not an assumption that every quotient admits weight-bounded lifts.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Let b₁,…,bₙ₋₁ be algebraically independent quotient lifts killed by the weight-preserving Jacobian derivation D. Prove that Frac(R) cannot contain both a slice s with Ds=1 and a nonzero eigenvector h with Dh=λh, λ≠0.",
    "why": "The slice is transcendental over K=ℂ(b₁,…,bₙ₋₁): differentiating a minimal relation lowers its degree. In a putative relation Σ pⱼ(s)hʲ=0 over K, each nonzero summand is a generalized eigenvector of eigenvalue jλ. These eigenvalues are distinct, so the summands are independent. Thus s and h would give two transcendental generators over K where only one is possible.",
    "compute": "Formalize the incompatibility lemma first, then apply it to DF=c+λF with c≠0. If λ=0, F/c is a slice, so D has no nonzero eigenvalue. On each finite weight space D is therefore nilpotent; use the last nonzero iterate as the pole in `isCoordinate_of_poleDescent`. If λ≠0, H=1+(λ/c)F is an eigenvector. A nontrivial Jordan chain Du=μu+v, Dv=μv would give the forbidden slice u/v, so each weight space is diagonalizable. Generate R by eigencomponents of the variables: at weight w, components involving only lower-weight variables are redundant, and every remaining component is affine-linear with nonzero scalar coefficient in a weight-w variable, hence a coordinate. Express H in these generators and select a nonzero monomial of eigenvalue λ. Same-cofactor rigidity makes H divide that monomial; irreducibility makes H associated to a coordinate factor. Audit this conditional theorem separately from the step deriving DF=c+λF from the lift bound."
  }
}
