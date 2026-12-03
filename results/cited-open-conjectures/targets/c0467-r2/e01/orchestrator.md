{
  "action": "swarm",
  "reason": "Search first for an obstruction visible in a few character values, before computing every coefficient of the equivariant Ehrhart series. Keep a separate search for noncyclic groups, where passing every cyclic restriction need not suffice.",
  "hypothesis": {
    "idea": "Small invariant hulls of two or more lattice orbits, including actions with no common fixed lattice point at height one, may have an effective numerator but incompatible fixed-point counts.",
    "why": "For a generator g of C4, every point fixed by g is fixed by g², so φ[1](g) > φ[1](g²) would be an immediate certificate of nonpermutation. For C6 there are two such comparisons, with g² and g³. For noncyclic groups the stronger test is whether the entire character is a nonnegative integer sum of transitive permutation characters.",
    "compute": "In parallel, test C4 and C6 orbit hulls for reversed fixed-count inequalities, and test small noncyclic actions such as D8 and C2³ against their transitive permutation characters. Skip invariant simplices: their fundamental parallelepipeds already give permutation bases. For each candidate compute F_g(t) = det(I−tρ(g)) Σ_{k≥0} |(kP)^g ∩ M_k| t^k exactly from the fixed rational polytope, tracking its Ehrhart period. Retain a witness only after proving polynomiality, checking every coefficient's irreducible multiplicities, and giving explicit vertices, action matrices, and an exact obstruction at t=1."
  }
}
