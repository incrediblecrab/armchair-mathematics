{
  "action": "deepen",
  "direction": "P",
  "reason": "Try to undo one pair identification in Kummer’s spectrahedral representation of the specialized Vámos cone. Unlike differentiating the whole determinant, a rank-two update can leave the extra factor unchanged. This gives an exact polynomial test before attempting a Lean cone proof.",
  "hypothesis": {
    "idea": "Write the identified pair as (s+d,s−d). By multiaffinity and swap symmetry, its polynomial is p₀−d²a, where a is the coefficient of s² in p₀. Starting from Kummer’s real pencil det L=h p₀, seek real vectors u,v for which det(L+i d(uvᵀ−vuᵀ))=h(p₀−d²a).",
    "why": "The determinant is even in d by transposition and has degree at most two by the update rank. Thus only the d² coefficient needs to match. If it does, h makes no extra cut: the split cone is convex and swap-invariant, so averaging (s,d) and (s,−d) puts (s,0) in the original cone, where h already makes no cut. The Hermitian pencil can then be realified.",
    "compute": "For each inequivalent pair, form the matrix C of signed complementary two-row, two-column minors of L. Match coefficients in wᵀCw=h a with w=u∧v, imposing the Plücker relations for decomposability. Check any witness by exact determinant expansion, then formalize the one-pair cone equality. Infeasibility excludes only this update on this pencil, not spectrahedrality."
  }
}
