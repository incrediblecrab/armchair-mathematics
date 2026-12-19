{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. At n=14 the lifting argument is sound, but the claimed exhaustive coverage depends on missing tables. Replaying that step will either rule out n=14 or identify specific placements worth testing.",
  "hypothesis": {
    "idea": "Every labeled capacity array at n=14 meeting the pair-count bound admits a projected 14-point selection with slack at least 6.",
    "why": "Each same-parity pair contributes to exactly one of eight directions, so every 29-point set meets the bound in some direction. A selection with slack at least 6 realizes every longitudinal sum, including the one needed for zero.",
    "compute": "Regenerate the capacity shapes from the pair-count bound rather than assuming the reported residual list is complete. Cover quotient labelings using only verified symmetries; in particular, do not normalize the four fibers independently. For each labeling not eliminated by a checked cut, maximize slack by DP on (length, parity sum, quotient sum), testing whether (14,0,0) reaches 6. If a labeling fails, enumerate placements inside its cells: report a counterexample only for an explicit 29-point set whose exact subset-count DP gives D_14(0)=0."
  }
}
