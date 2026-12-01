{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the ternary spread search retained or deleted whole lines. One tractable test remains: vary occupancy independently on 13 lines while keeping rank fixed.",
  "hypothesis": {
    "idea": "Let P=PG(2,3). In F₃³ ⊕ F₃³ take the projective columns (u,0) and (0,u) for every [u]∈P. Add (u,u) for [u]∈S and (u,−u) for [u]∈T, where S,T⊆P are independent choices. Test these rank-six matroids and their rank-five single-point contractions.",
    "why": "The two coordinate planes guarantee rank six. Each line joining (u,0) to (0,u) now contains two, three, or four retained points. Even at fixed occupancy counts, changing which partial lines align in a diagonal plane changes the flag incidences entering the discriminant.",
    "compute": "Enumerate the 2²⁶ ordered mask pairs modulo simultaneous PGL(3,3) and interchange of S,T. Build each flat lattice once; use [p,1] for each point-orbit contraction. Compute the quadratic gamma discriminant Δ=g₁²−4g₀g₂ from exact flag counts for every case, not just those failing a pair inequality. For any Δ<0, give S,T and the contracted point if applicable, then independently compute H* by the defining incidence inverse and certify its nonreal roots by an exact Sturm count."
  }
}
