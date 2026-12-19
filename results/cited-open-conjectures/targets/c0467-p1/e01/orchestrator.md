{
  "action": "swarm",
  "reason": "A first round should test distinct obstructions. For cyclic composite groups, fixed-point counts must be monotone under subgroup inclusion. For noncyclic groups, even monotone counts may be incompatible with any single orbit decomposition.",
  "hypothesis": {
    "idea": "Search small nonsimplicial lattice polytopes with actions of C4, C6, and the dihedral group of order 8. Prioritize affine actions and lattices that do not split integrally into the rational invariant subspaces.",
    "why": "For C4, a single inequality φ[1](g) > φ[1](g²) rules out a permutation action: every point fixed by g is fixed by g². A fractional fixed section can make the latter trace small. The dihedral search tests orbit constraints that no single comparison detects.",
    "compute": "For each conjugacy class, compute the exact rational series det(I−tρ(g)) times the Ehrhart series of the fixed section, counting in the original height slices. Keep only polynomial cases and decompose every coefficient into irreducibles to certify effectiveness. At t=1, test the character against the nonnegative integer span of the transitive characters Ind_H^G(1); retain an explicit polytope, action matrices, and a violated inequality or exact orbit obstruction for any hit."
  }
}
