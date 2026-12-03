{
  "action": "deepen",
  "reason": "The evidence favors the inequality, but the PSU₆(2) actions on totally isotropic 2- and 3-spaces remain untested. Both admit an exact count from semisimple classes alone, without subgroup fusion data.",
  "hypothesis": {
    "idea": "Test every totally isotropic k-space action of PSUₙ(2), starting with (n,k)=(6,2),(6,3), then covering 4≤n≤18.",
    "why": "For a self-dual irreducible factor of degree d and multiplicity m, the attainable invariant isotropic dimensions are exactly dj for 0≤j≤⌊m/2⌋: the unipotent part fixes a full isotropic flag in the unitary centralizer factor. For a dual pair of degree d and multiplicity m on each side, they are dj for 0≤j≤m, realized inside one side. Dimensions add across primary components, so one calculation tests every k.",
    "compute": "Enumerate determinant-one semisimple classes s in Uₙ(2). For each, form the set of attainable dimension sums and put C=C_U(s). For every absent k, add 3|C|₂²/|C| to δₙ,ₖ: |C|₂² counts the unipotent elements of C, and 3 is the index of SU in U. Central scalars fix every subspace. Check that the unfiltered sum of weights is 1 in each rank, then compare each exact fraction with 89/325 by cross multiplication."
  }
}
