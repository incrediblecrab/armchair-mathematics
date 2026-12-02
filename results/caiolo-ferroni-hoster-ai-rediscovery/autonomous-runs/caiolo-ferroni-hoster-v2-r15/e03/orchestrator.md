{
  "action": "deepen",
  "reason": "The common separators at ranks 9–16 were found for cores whose nonempty projection fibers all had the same size. Make selected fibers singletons while leaving others full. This changes their size ratio to q^dim(K) while preserving enough symmetry for an exhaustive search.",
  "hypothesis": {
    "idea": "In V=K⊕Q, color each projective direction of Q full, thin, or absent. Over a full direction retain every point projecting to it; over a thin direction retain only its point in the section Q. Retain all or none of PG(K). Test all spanning colorings with both full and thin directions, up to projective equivalence, first for Q=F_3^3 and then for Q=F_2^4 at total ranks 7, 9, 11, and 13.",
    "why": "A flat containing a full direction can acquire kernel dimensions from differences of lifts; a flat supported only on thin directions cannot do so without retained kernel points. These two kinds of intervals contribute differently to flag counts and were not distinguished by the previous full-fiber search.",
    "compute": "Group ambient subspaces W by j=dim(W∩K), U=proj_Q(W), and T=W∩Q. Keep W as a flat span exactly when the full directions in U and thin directions in T together span U, and either j=0, kernel points are retained, or U contains a full direction. For a subtype (i,U',T') inside W require i≤j, U'≤U and T'≤B=U'∩T. Writing b=dim B, its multiplicity is GaussianBinomial(j,i;q) times q^((j-i)(dim U'-b)) times the number of injections B/T'→F_q^(j-i), by counting lifts of the projection map. Use these counts in H*=A⁻¹V. For any apparent failure, report the coloring and kernel dimension, independently recompute H* by reduced-kernel inversion, and certify failure by an exact Sturm count against its squarefree degree."
  }
}
