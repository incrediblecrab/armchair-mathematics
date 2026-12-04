{
  "action": "deepen",
  "direction": "P",
  "reason": "Target doubling sets of uniformly sparse Hilbert vectors without assuming any mixed vertices exist. This tests whether the full-product result can be replaced by an induction that removes one active coordinate at a time.",
  "hypothesis": {
    "idea": "Prove uniform charts for finite b-doubling subsets of ℝᵃ × Σₛ, where Σₛ consists of vectors with at most s nonzero coordinates. Let t be the s-th largest coordinate magnitude, zero if fewer than s are nonzero. Soft-threshold z at t to obtain πz ∈ Σₛ₋₁. Use B(u,z) = (u,t,πz) as the inductive base map; retaining t is essential.",
    "why": "On each fixed signed support, z is recovered from πz by adding t times the sign vector, so B controls distances there. In a base ball of radius r with t much larger than r, representatives of distinct signed supports are separated by order t in the source yet lie in one source ball of radius O(√s·t). Doubling bounds their number. When t is at most order r, all preimages already lie in a source ball of radius O(√s·r). Thus the base image should remain uniformly doubling.",
    "compute": "First Lean-check the two-regime packing bound for B(S). Then show every pair not separated by B has distance comparable, with constants depending only on s, to its larger threshold t. Detect those pairs by distance-to-net bumps localized to dyadic t-bands, colored by packing and reused across separated bands. Combine with the inductive chart. This would prove the sparse case, not P itself."
  }
}
