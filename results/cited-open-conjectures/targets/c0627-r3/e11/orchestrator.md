{
  "action": "deepen",
  "reason": "At q=3, k=7 and ranks 6 and 7, three singleton sites are the first multiplicity pattern not covered by the reported one-singleton bound. Test this entire case with a split weight enumerator: it expresses the indexed witness count as a sum of nonnegative integers, so avoidance forces every contributing coefficient to vanish.",
  "hypothesis": {
    "idea": "Every cap sequence with three singleton sites and 15 doubled sites in rank 6, or 16 doubled sites in rank 7, contains a zero-sum subsequence of length 21.",
    "why": "Let C be the ternary code obtained by evaluating affine functions on the distinct sites. A word of its dual records multiplicities whose group sum and length are both zero modulo 3. If its singleton entries are binary with s ones, and its doubled-site entries have u ones and v twos, it gives exactly 2^u indexed witnesses when s+u+2v=21. The three singleton sites are affinely independent because they lie in a cap, so their ordered evaluations take every ternary triple equally often.",
    "compute": "Keep the three singleton coordinates ordered and enumerate symbol counts on the doubled sites. For each possible affine dimension a, impose the split MacWilliams identities, nonnegative integer coefficients, dual minimum distance at least four, and exactly 3^(a-2) primal words per ordered singleton triple. Set every dual coefficient contributing to length 21 to zero and test exact feasibility. An infeasibility certificate excludes the pattern; a feasible table is only a filter. For surviving tables, normalize the singletons to 0,e1,e2 and search for realizing sites. Nominate only an explicit 33- or 35-term sequence whose unrestricted integer subset DP gives N_21=0."
  }
}
