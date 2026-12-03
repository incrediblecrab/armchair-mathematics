[
  {
    "idea": "Prove `VP F ⊆ VNP F` with zero witnesses, reducing `¬P` to equality over one field.",
    "why": "This isolates strictness as the only open obligation and needs no circuit-size overhead.",
    "compute": "In Lean, prove that `rename h` preserves `Computes f s` by renaming every gate of the witnessing list. Take `r n = 0` and `g n = rename Sum.inl (f.poly n)`. Renaming does not increase total degree, and the Boolean sum has exactly one term because `Fin 0 → Bool` is a singleton.",
    "progress_signal": "Compile the inclusion with the original VP exponent, then derive `¬P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F`."
  },
  {
    "idea": "Build a characteristic-independent separation candidate: the directed Hamiltonian-path polynomial.",
    "why": "A polynomial circuit lower bound ruling out VP for this family over every field would prove `P`. Ordered path positions give each directed path exactly one witness, so its coefficient stays 1 in every characteristic.",
    "compute": "For `m = n+1`, use `m²` Boolean witnesses `y[i,v]` encoding the vertex at each position. For every row and column multiply in `H(z) = ∑ j, z[j] * ∏ k ≠ j, (1-z[k])`. For each adjacent position pair multiply in `∑ u v, y[i,u] * X[u,v] * y[i+1,v]`. Start with the evaluation lemmas before formalizing the O(m³) gate bound.",
    "progress_signal": "Prove in Lean that `H` evaluates to 1 exactly on one-hot Boolean vectors and to 0 otherwise. Then show the verifier evaluates to the path monomial on permutation matrices and to 0 on all other assignments. This establishes the witness identity, not the lower bound."
  },
  {
    "idea": "Over `ZMod 2`, reduce Boolean summation to retaining exactly the monomials that contain every witness variable, then erasing their witness factors.",
    "why": "If this operation preserves VP bounds, `VP (ZMod 2) = VNP (ZMod 2)` and hence `¬P`. The operation tests positive exponents, not exponents equal to one.",
    "compute": "Prove the formula first for `monomial d c`. If a witness is absent, flipping its bit pairs equal summands, which cancel. If every witness occurs, only the all-true assignment contributes. Extend by additivity over the polynomial support.",
    "progress_signal": "Compile the monomial formula and deduce that the Boolean sum is zero whenever `g.totalDegree < r`. The one-witness case `g = y²` must instead give 1; it distinguishes the proposed operation from ordinary squarefree coefficient extraction."
  }
]
