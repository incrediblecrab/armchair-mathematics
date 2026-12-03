{
  "action": "deepen",
  "reason": "The formal statement is the classical complex Hilbert-space invariant subspace problem, for which no general solution is known. A useful partial Lean target is an exact characterization of a counterexample.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For fixed H and T, a nontrivial closed invariant subspace exists if and only if some nonzero x has a proper closed linear span of its forward orbit.",
    "why": "The orbit includes x at n = 0, so its closed span is nonzero. It is the smallest closed invariant subspace containing x. Thus a counterexample requires every nonzero vector to be cyclic, not just one.",
    "compute": "Define C x as the topological closure of the complex span of {T^[n] x | n : ℕ}. Prove `C x ≤ (C x).comap T.toLinearMap`: the comap is closed by continuity and contains every orbit generator by the successor iterate identity. For the converse, choose a nonzero x in a given nontrivial closed invariant M and prove C x ≤ M by induction on orbit iterates and closedness."
  }
}
