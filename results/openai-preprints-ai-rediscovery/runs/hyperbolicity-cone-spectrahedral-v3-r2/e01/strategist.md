[
  {
    "idea": "Reduce `P` to homogeneous multiaffine real-stable polynomials by polarization.",
    "why": "For nonconstant hyperbolic p, choose a basis of interior cone directions summing to e. Gårding’s change-of-direction theorem makes p real stable in these coordinates. Polarizing each variable preserves stability, and identifying the copies of each variable recovers p.",
    "compute": "First prove in Lean that for any rectangular real matrix L and polynomial q, `linePolynomial (q ∘ L) e x = linePolynomial q (L e) (L x)`, with composition implemented by linear substitution. Pull back a pencil A by setting Bᵢ = ∑ⱼ Lⱼᵢ Aⱼ.",
    "progress_signal": "A compiled lemma transporting a spectrahedral certificate for q to its linear substitution, without an injectivity assumption. It handles both the basis change and the diagonal specialization; polarization and change of direction remain separate obligations."
  },
  {
    "idea": "Construct a spectrahedral certificate for every hyperbolic homogeneous quadratic, including singular ones.",
    "why": "Normalize p(e) = 1 and write p(x) = B(x,x). Set b(x) = B(e,x). Hyperbolicity makes the discriminant form xᵀGx = b(x)² − p(x) nonnegative. The two line roots are nonnegative exactly when b(x) ≥ 0 and b(x)² ≥ xᵀGx.",
    "compute": "Prove the standalone block-matrix lemma: for G positive semidefinite, the linear pencil [[b, xᵀG], [Gx, bG]] is positive semidefinite exactly under those two inequalities. For b > 0, complete the square in its quadratic form; for b = 0, use xᵀGx = 0 iff Gx = 0. No inverse of G is needed.",
    "progress_signal": "The block lemma yields `IsSpectrahedral (hyperbolicityCone p e)` under the extra hypothesis `p.IsHomogeneous 2`, with an explicit pencil of size `Fintype.card ι + 1`."
  },
  {
    "idea": "Test a negative answer on the Vámos basis polynomial V by constraining the determinant multiplier rather than assuming it is absent.",
    "why": "After removing the common kernel, a representing pencil at the all-ones direction would have determinant Vh: irreducibility and a smooth open boundary patch force divisibility by V. Its coordinate matrices are positive semidefinite, so the ranks of their subset sums obey Ingleton’s inequality.",
    "compute": "Partition eight elements into pairs A,B,C,D. Form V from all four-subsets except AB, AC, AD, BC, BD, where juxtaposition denotes union. For r_f(S) = degₜ f(1 + t·1_S), subtract the rank sum on A,B,CD,ABC,ABD from the sum on AB,AC,AD,BC,BD. For a normalized pencil determinant this difference must be nonnegative.",
    "progress_signal": "Exact enumeration gives 15 − 16 = −1 for V and 0 for the linear form ∑ᵢxᵢ. Degree additivity therefore excludes every determinant Vᵏ(∑ᵢxᵢ)ᵐ with k > 0, regardless of matrix size. An unrestricted multiplier h must contribute at least +1; excluding only the displayed family does not prove `answer_notP`."
  }
]
