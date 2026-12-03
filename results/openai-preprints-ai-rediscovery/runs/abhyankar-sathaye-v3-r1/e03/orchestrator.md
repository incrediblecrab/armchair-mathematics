{
  "action": "deepen",
  "reason": "Rule out reducible fibers as a counterexample strategy in every dimension. This gives a concrete Lean target using only units and total degree, without assuming the embedding conjecture.",
  "direction": "bound",
  "hypothesis": {
    "idea": "If F is nonconstant and satisfies QuotientIsPolynomialRing n F, then F − C c is irreducible for every c : ℂ.",
    "why": "For c ≠ 0, a factorization F − C c = G H makes both factors units modulo F. Units in the target polynomial ring are nonzero scalars, so G is congruent to a scalar a modulo F. If both factors are nonconstant, then G − C a is a nonzero multiple of F of total degree strictly less than that of F, a contradiction. For c = 0, the quotient is a domain, so (F) is prime.",
    "compute": "First prove in Lean that a polynomial of total degree below that of F whose residue is a unit must be constant. Apply this lemma to a putative factorization and record the all-fibers theorem separately from answer_P."
  }
}
