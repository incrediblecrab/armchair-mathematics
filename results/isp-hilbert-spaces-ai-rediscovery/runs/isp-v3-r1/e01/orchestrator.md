{
  "action": "extremes",
  "reason": "The statement is the classical Hilbert-space invariant subspace problem, open in this generality. A useful first Lean target is an exact characterization of a counterexample, rather than a special case requiring extra assumptions on T.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For fixed H and T, a nontrivial closed invariant subspace exists iff there are nonzero x and y such that y is orthogonal to Tⁿx for every natural n, including zero.",
    "why": "Given such a pair, the closed linear span of the iterates contains x and lies in the proper subspace y⊥. Conversely, from a nontrivial closed invariant M, choose nonzero x in M and nonzero y in M⊥. Thus a counterexample is exactly an operator for which every nonzero vector has dense orbit span.",
    "compute": "Prove the equivalence in Lean. For the key invariance step, let C be the closed orbit span and show that the closed submodule T⁻¹(C) contains every orbit generator, hence contains C. This isolates the unresolved step: producing the orthogonal pair for arbitrary T."
  }
}
