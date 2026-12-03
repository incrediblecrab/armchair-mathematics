{
  "action": "deepen",
  "reason": "Target η=1 first. The nearest Horn wall need not be a prefix wall, but its puzzle gives an exact decomposition into at most 16 cases, independent of partition size.",
  "hypothesis": {
    "idea": "Every remaining Horn-strict rank-eight boundary with η=1 has at least four integer hives across its puzzle defect classes.",
    "why": "For a minimizing rank-r Horn facet, the puzzle expresses its slack as a sum of r(8−r) nonnegative integer rhombus slacks. When the sum is one, exactly one rhombus has slack one and all others have slack zero. These cases partition the integer fiber; no off-wall factorization assumption is needed.",
    "compute": "For each minimizing facet up to symmetry, impose the remaining gap-cost restrictions but no gap-size cutoff. For each possible defect location, eliminate the fixed rhombus equations over the integers. Project the conditions for k distinct lexicographically ordered hives onto the common boundary variables for k=1,2,3,4. Test for a boundary where the class counts, each truncated at four, sum to exactly three. For any witness, enumerate its three base LR tableaux and compute exact stretch counts until one differs from both predictions; for exclusions, retain the projection or infeasibility certificates."
  }
}
