{
  "action": "deepen",
  "reason": "Search the entire 15-site Boolean family in C₅⁷ rather than sampling supports. When the sites are variables, relabeling reduces the 120 deficit profiles to two. Here D=29 and K=6, so a 58-term sequence with N₃₀=0 would refute the conjecture.",
  "hypothesis": {
    "idea": "Seek 15 distinct columns of a 7×15 binary matrix with capacities (2,4,…,4) or (3,3,4,…,4) that avoid a 30-sum. A necessary condition for either profile is that no two disjoint six-column sets have equal sums modulo five.",
    "why": "Given such a collision, take two copies of each column on one side and three on the other. The 30 terms sum to zero. Either orientation fits the split deficit; for a single capacity-two site, orient its side to use two copies. Thus one collision rules out every deficit placement on that support.",
    "compute": "For each of the two profiles, synthesize seven binary row masks. Complement rows to fix their first bit to zero, which preserves zero sums of length 30. For each candidate, bucket the 5,005 six-subsets by sum and check for a disjoint collision. If found, require a future row to distinguish the two sums. Otherwise enumerate v in the mod-five kernel of the matrix augmented by an all-ones row, retaining 0≤v≤m and integer sum 30. Full augmented rank eight can be imposed without loss: replacing a dependent row by an independent binary mask preserves avoidance. This leaves 5⁷ kernel vectors per candidate. Each retained v gives the necessary cut that some future row has nonzero dot product with v. For a survivor, report the columns, capacities, and exact indexed count N₃₀=Σᵥ∏ᵢ binom(mᵢ,vᵢ). Only certified infeasibility for both profiles excludes the family; a timeout does not."
  }
}
