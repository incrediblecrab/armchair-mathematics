{
  "action": "deepen",
  "reason": "Search the asymmetric quartic case directly. If a function with zero-side sensitivity ≤2 and one-side sensitivity ≤4 has fractional packing weight q>8 at zero, the OR of two disjoint copies has sensitivity ≤4 and packing weight 2q>16. That gives an amplification seed for ¬P without requiring an integral violation in either copy.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search degree-at-most-four Boolean functions with f(0)=0 on 15–21 active coordinates. Do not assume symmetry or restrict the packing to pairs.",
    "why": "The load bound 2q≤n+2 forces n≥15. Counting crossing edges from both colors bounds total influence by 8/3; each active quartic derivative has density at least 1/8, so n≤21. Every inclusion-minimal sensitive block has size at most four, since deleting each of its coordinates gives a crossing at its true endpoint.",
    "compute": "Encode the algebraic normal form and add sensitivity constraints at violating inputs. For each candidate, solve the exact rational packing LP on its sensitive blocks of size at most four. If its optimum is ≤8, use a dual cover of cost ≤8 to add a cut: some block of size at most four with cover weight <1 must be true at its endpoint. This excludes every table certified by that cover, not just the candidate. For a hit, export the coefficients and rational packing for Lean verification and amplification."
  }
}
