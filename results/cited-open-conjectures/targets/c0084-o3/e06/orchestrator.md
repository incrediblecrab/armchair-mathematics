{
  "action": "deepen",
  "reason": "Affine G₂ produced 253 bases where covers missed positivity, but increasing the corank cutoff would still leave every higher corank open. An exact Presburger search can test this type at all coranks at once.",
  "hypothesis": {
    "idea": "Decide whether any affine G₂ interval has a zero-defect base below positivity but no positive upward reflection neighbor. Take J empty by the coset reduction.",
    "why": "In the chamber length formula, clipping each positive dominant coordinate to 1 preserves the finite correction. Restoring the excess coordinates prepends length-additive translations, giving finitely many reduced-word templates P^a Q^b R. A subword scan need only track the finite Weyl part as state and accumulate coroot displacement and block counts as weights. Its effective Parikh image therefore gives an exact Presburger predicate for Bruhat comparison.",
    "compute": "For each of the six positive roots α, split the images r_(α,k)y according to which side of α=0 their alcoves occupy. On each side, one outward translation is two Bruhat-increasing reflections in the walls α=0 and α=1. Thus the admitted indices on each ray form a finite initial segment; encode its length, allowing zero, and sum the twelve lengths to obtain d_w(y). Check the predicate on the recorded length-46 near miss, then query for a failing triple (x,z,w) with no corank bound. Verify any returned words independently by subwords; only an unsatisfiability result rules out this type."
  }
}
