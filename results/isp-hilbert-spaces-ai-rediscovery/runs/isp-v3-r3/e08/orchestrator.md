{
  "action": "team",
  "reason": "A scalar shift preserves every invariant subspace. The norm-closure criterion for nilpotents suggests a common test case for both directions: prove that every counterexample can be shifted into that closure, then study what survives norm approximation.",
  "direction": null,
  "hypothesis": {
    "idea": "Run three tracks: establish the nilpotent-approximation reduction; seek a nontrivial limit of invariant subspaces of the approximants (P); and try to construct a norm limit in which every nonzero vector is cyclic (notP).",
    "why": "For a putative counterexample, every spectral shift is injective with dense nonclosed range, so the spectrum equals the Fredholm essential spectrum. A disconnected spectrum would give a nontrivial Riesz projection. After shifting a spectral point to zero, check the exact hypotheses of the nilpotent-closure theorem; do not assume the approximants are finite rank.",
    "compute": "For the P track, if N_j → T and Q_j projects onto ker(N_j^k_j), then ‖(I−Q_j)TQ_j‖ ≤ ‖T−N_j‖. Formalize the sufficient condition that Q_j converges strongly and both Q_j and I−Q_j retain a fixed nonzero anchor; the hard step is selecting such kernels. For notP, test polynomial witnesses on whole balls: for a unit center v, target e and tolerance ε, the bound ‖p(N_j)v−e‖ + r‖p(N_j)‖ + ‖p(T)−p(N_j)‖ < ε certifies every unit vector within r of v. Bound the last term from the perturbation tail. For each basis target and tolerance, the certified balls must cover the entire unit sphere, not merely a dense subset."
  }
}
