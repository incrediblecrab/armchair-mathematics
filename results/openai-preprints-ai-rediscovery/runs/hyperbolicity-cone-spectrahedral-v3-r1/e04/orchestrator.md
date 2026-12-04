{
  "action": "synth",
  "direction": "P",
  "reason": "The stable-coordinate and polarization reductions were checked separately. Assemble them into one axiom-audited equivalence, and use the orthant result to put the remaining pencil problem in a form that is useful for either direction.",
  "hypothesis": {
    "idea": "P is equivalent to this assertion: for every nonconstant homogeneous multiaffine real-stable Q with Q(1) ≠ 0, there are PSD matrices Aᵢ summing to I such that, for every x, the least eigenvalue of ∑ᵢ xᵢ Aᵢ equals the least root of Q(t1−x).",
    "why": "Orthant inclusion forces each Aᵢ to be PSD. The kernel of their sum is then their common kernel, so compression preserves the cone and congruence normalizes the sum to I. The least eigenvalue and least root are both the largest s for which x−s1 belongs to the cone.",
    "compute": "First compile the unrestricted multiaffine equivalence using the reported lift and l00–l02. Then prove normalization and the shift identity, handling constants separately so neither a least root nor a positive compression dimension is assumed there. Run #print axioms on the assembled equivalence."
  }
}
