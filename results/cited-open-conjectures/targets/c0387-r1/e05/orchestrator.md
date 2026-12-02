{
  "action": "synth",
  "reason": "The negative smooth Fano hulls failed because primitive edges forced a forbidden clique. Changing the lattice can subdivide those edges without changing the hull. Unlike another search over liftings in the original lattice, this directly targets the observed obstruction.",
  "hypothesis": {
    "idea": "A negative hull may retain a negative higher γ-coefficient in a finite-index overlattice that preserves reflexivity and breaks every known forbidden clique.",
    "why": "For primitive facet normals u_F at height one, the largest allowed overlattice is M_max={x : ⟨u_F,x⟩ is integral for every F}. Every intermediate lattice preserves reflexivity. A previously forbidden clique remains forbidden unless at least one of its edges gains an interior lattice point: enlarging the lattice cannot cure affine dependence or lower a simplex's lattice index.",
    "compute": "Compute M_max/M by Smith normal form for the negative hulls. For each forbidden clique, record the cosets represented by points of M_max in the relative interiors of its edges; discard the hull if any clique has no such coset. Enumerate subgroups meeting every recorded set, smallest index first. Recompute L(k) in each resulting lattice through k=⌊d/2⌋; reflexive palindromy determines the remaining h* coefficients. Only for a surviving negative γ, seek an explicit regular lifting and verify all maximal determinants and all minimal nonfaces in the new lattice."
  }
}
