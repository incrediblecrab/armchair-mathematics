{
  "action": "deepen",
  "reason": "Pursue P through invariant subspaces of finite compressions. Their orthogonal projections need not converge to a projection, but the operator inequality encoding invariance survives weak limits. This isolates a quantitative selection problem rather than assuming that a limiting subspace exists.",
  "direction": "P",
  "hypothesis": {
    "idea": "Choose finite-rank orthogonal projections E_n increasing strongly to I and put T_n = E_n T E_n. Seek fixed unit vectors a,b and δ > 0 such that, for every m ≥ 1, some n ≥ m admits a T_n-invariant subspace of ran E_n whose orthogonal projection Q satisfies ‖Qa‖ ≥ δ and ‖Qb‖ ≤ 1/m.",
    "why": "Invariance gives T_n Q T_n* ≤ ‖T‖² Q. Along the selected sequence, T_n and T_n* converge strongly, so a weak operator limit R of the projections satisfies T R T* ≤ ‖T‖² R. The two bounds give ⟨Ra,a⟩ ≥ δ² and Rb = 0. The inequality makes ker R invariant under T*, so (ker R)ᗮ is nonzero, proper and invariant under T. No idempotence of R is needed.",
    "compute": "Formalize this conditional implication first. Then test the selection step on compressions to span{u,Tu,…,Tⁿu} for cyclic u: among invariant subspaces with ‖Qb‖ ≤ 1/m, bound the largest attainable ‖Qa‖. Start with compressions having a single Jordan block, where the invariant subspaces form one explicit flag. The unresolved step is a lower bound uniform in m for fixed a,b, not the existence of a flag at each finite stage."
  }
}
