{
  "action": "deepen",
  "direction": "P",
  "reason": "Reduce the field quantifier for the Hamiltonian-path candidate. It suffices to prove its lower bound over the algebraic closure of each prime field: a small circuit over any field of that characteristic would give one of the same size over that closure. This does not assume the lower bound.",
  "hypothesis": {
    "idea": "For a field extension K/k and a polynomial p over k, prove that if p has an s-gate circuit over K, then it has an s-gate circuit over AlgebraicClosure k.",
    "why": "The finitely many gate constants generate a finitely generated k-subalgebra A of K. By Zariski's lemma, the residue field at a maximal ideal of A is finite over k, so it embeds into AlgebraicClosure k. Specialization preserves every gate equation and fixes the coefficients of p.",
    "compute": "In Lean, lift the first s gates to polynomials over A and recover the output identity by injectivity of coefficient mapping along A ↪ K. Map this circuit through the residue field without changing its gate indices. Apply the lemma separately at each family index; no common specialization across indices is needed."
  }
}
