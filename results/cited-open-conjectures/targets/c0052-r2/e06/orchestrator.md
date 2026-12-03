{
  "action": "deepen",
  "reason": "The six gamma roots shared separators across all 7,176 tested prefixes of size 36. Backward propagation can test whether those separators persist across all 2^35 prefixes without checking every profile individually.",
  "hypothesis": {
    "idea": "For every ordered prefix of size 36 followed by block 19, row i=15 has alternating signs in G(−w) at 0, 1/19, 1/7, 1/3, 1, 2, and +∞.",
    "why": "Each separator evaluation is a linear functional of the prefix enumerator. Reachable prefixes have nonnegative gamma coefficients, so a functional with the required strict sign on every gamma basis vector certifies every remaining prefix at once. This does not require the incoming groups to interlace.",
    "compute": "Pull the seven evaluations backward through block 19 using exact arithmetic; at +∞ use the degree-six leading coefficient. Discharge each sign certified on the gamma basis. For unresolved signs, branch on the preceding block size and pull back again. Count the profiles certified by each pruned branch. If an actual prefix misses a separator, reconstruct its exact P_i and Sturm-count its square-free part: only a real-root count below the square-free degree is a counterexample."
  }
}
