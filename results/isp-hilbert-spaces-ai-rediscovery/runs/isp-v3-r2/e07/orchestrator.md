{
  "action": "deepen",
  "reason": "Return to arbitrary T rather than another binary-model case. When neither T nor T* has an eigenvector, the quasitriangularity criterion gives finite-rank projections P_n ↑ I with ‖(I−P_n)TP_n‖ → 0. Unlike Krylov truncations, these control invariance leakage in operator norm. Neither Lean answer is established.",
  "direction": "P",
  "hypothesis": {
    "idea": "Choose a subsequence and orthogonal projections Q_j onto invariant subspaces of the finite compressions P_{n_j}TP_{n_j}. Seek unit vectors x_j in ran Q_j with summable successive distances, while keeping one fixed unit vector h at distance at least δ > 0 from every ran Q_j. Only one vector must stabilize, not the whole sequence of projections.",
    "why": "Every such cut inherits the compression's leakage bound. Thus M = {v : ‖(I−Q_j)v‖ → 0} is closed and T-invariant: ‖(I−Q_j)Tv‖ ≤ ‖T‖‖(I−Q_j)v‖ + ‖(I−Q_j)TQ_j‖‖v‖. It contains the unit limit of x_j and excludes h. The missing step is selecting compatible cuts, not passing to the limit.",
    "compute": "Formalize the leakage criterion in Lean, then target a finite extension estimate: at a later compression, minimize dist(x_j, ran Q) over invariant cuts with dist(h, ran Q) ≥ δ. A bound of 2⁻ʲ along a selectable path suffices by normalizing Qx_j. Vary the compression and Schur ordering; a good cut at each size without a compatible path does not suffice."
  }
}
