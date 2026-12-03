{
  "action": "deepen",
  "reason": "An exact row search can both find a counterexample and certify that smaller rows will never fail, without choosing an arbitrary iteration cutoff.",
  "hypothesis": {
    "idea": "A moderate n passes ordinary log-concavity but develops a negative entry after several applications of L.",
    "why": "The vulnerable indices are those where a_k² is close to a_{k-1}a_{k+1}. Conversely, if every index satisfies a_k² ≥ ((3+√5)/2)a_{k-1}a_{k+1}, that condition is preserved by L and the row is certified forever.",
    "compute": "Search n in increasing order, initially through 60. By RSK, compute P_{n,k} as the sum of (n!/∏h(c))² over partitions of n with first row k. Check that each row sums to n!, zero-pad it, and iterate L simultaneously in exact integers. For x=a_k² and y=a_{k-1}a_{k+1}, test the invariant exactly by x≥2y and x²−3xy+y²≥0 at every index. At the first negative entry, report n, k, iteration j, and the three exact entries of L^(j−1) whose center square minus neighbor product is negative."
  }
}
