{
  "action": "deepen",
  "reason": "Relaxing binary spikes tests what the sparse paving search could not: the same circuit-hyperplane correction applied to a matroid with many four-element circuits. Spike symmetry makes the full relaxation range accessible without enumerating matroids.",
  "hypothesis": {
    "idea": "In rank r ≥ 7, take the binary spike with tip v = Σe_i and legs {e_i, e_i+v}. Relax the first h odd transversals in lexicographic order, for 0 ≤ h ≤ 2^(r−1). Test whether two negative gamma roots collide and leave the real axis as h varies.",
    "why": "Each odd transversal is a circuit-hyperplane, and distinct ones share at most r−2 elements. Relaxing one replaces that hyperplane by its r subsets of size r−1. Since a flag uses at most one rank-(r−1) flat, the flag-count correction is additive and depends only on h.",
    "compute": "Start at r=7 and increase rank. Compute the unrelaxed H* by the incidence recurrence, grouping proper flats into partial transversals on at most r−2 legs, the tip with at most r−2 whole legs, and full odd transversals. Derive the single-relaxation increment from the changed flags and check it by direct inversion at r=7, h=1. For each rank, test whether the endpoint gamma polynomials have a common interlacer; if so, all h pass. Otherwise isolate the discriminant and leading-coefficient zeros in h and use exact Sturm counts at integer representatives of each cell and at integral boundaries. For a failure, report r, h, the exact polynomial, and a squarefree Sturm certificate distinguishing nonreal roots from repeated negative roots."
  }
}
