{
  "action": "swarm",
  "reason": "The log tests only a few sporadic stabilizers. A catalogue-wide scan can check many more actions exactly, without assuming that two actions of the same simple group have similar derangement proportions.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer meets classes whose combined size exceeds 236|G|/325.",
    "why": "This is exactly the condition for a counterexample. A realized coset permutation character determines which classes meet the stabilizer, even when element orders alone cannot distinguish them.",
    "compute": "Split the scan among sporadic, exceptional Lie-type, and classical simple groups in the GAP character-table and table-of-marks libraries. For each realized maximal coset character χ, compute D = Σ_{χ(C)=0}|C| and rank actions by D/|G|. Use the known Tits action as an equality check. For any negative margin 325D−89|G|, retain G, the embedded stabilizer, the zero classes and their sizes, then verify by subgroup fusion or an independent coset action. Record missing character data as untested, not as an exclusion."
  }
}
