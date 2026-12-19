{
  "action": "deepen",
  "reason": "At order 23, the Δ=8 branch reuses the order-14 residual search. With a cop fixed at g, adding entrances gives the cops more routes but gives a surviving robber no new moves. A winning partial layout can therefore rule out all its completions.",
  "hypothesis": {
    "idea": "Every connected order-14 residual H compatible with eight entrances either admits a three-cop win with g fixed or has no P₆-free completion of maximum degree eight.",
    "why": "Each entrance z needs a nonempty footprint T=N(z)∩H, or z folds onto g. For every induced path a-b-c-d in H with a∈T, T must meet {b,c,d}; otherwise g-z-a-b-c-d is an induced P₆.",
    "compute": "Reuse the order-14 catalog only where its filters remain valid at Δ=8; regenerate branches pruned by the old degree cap. Keep two-cop-resistant H, enumerate footprints satisfying the path and degree constraints, and test both adjacency choices for each entrance pair. Prune a partial layout when two mobile cops can win against a robber confined to H using only the routes already present. For each surviving eight-entrance completion, check induced P₆ exclusion and solve the unrestricted three-cop game exactly, including passes and repeated positions. Report a counterexample only with adjacency and a closed evasion certificate covering every initial placement."
  }
}
