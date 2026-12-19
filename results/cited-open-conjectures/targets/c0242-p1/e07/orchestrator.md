{
  "action": "deepen",
  "reason": "Search by number of jumps rather than support width. A reflected profile with at most eight jumps can be dense and have arbitrarily long runs, yet four paired jumps suffice to describe it. Two exact moment equations test this entire family.",
  "hypothesis": {
    "idea": "Search for a reflection-symmetric counterexample with at most eight jumps at every n from 8193 through 16384 not already excluded by the prime bound.",
    "why": "Put m=n−1 and J(k)=F(k+1)−F(k). Taking a difference lowers both dimension and degree by one, so it preserves the deficit. Reflection gives J(m−k)=−J(k), leaving at most four nonzero positions k<m/2. With e=n mod 2 and x=m−2k, deficit at least four is equivalent to Σ J(k)(−1)^k binom(m,k)x^e(1,x²)=(0,0) over that half-row. The nonzero J(k) alternate in sign, with the first positive up to complement.",
    "compute": "For descending odd primes m/2<p≤m, Lucas reduction exposes only k≤m−p. Partition the half-row at these cutoffs. In the first occupied block enumerate one to four jumps, using pair-sum matching for four, and retain every pattern passing both coordinates modulo p. Extend survivors at later cutoffs without exceeding four jumps; include the final center block and the case where it is the first occupied block. Check survivors with exact integers. For a hit, integrate the mirrored jumps from F(0)=0, report the support intervals, and verify all four order-(n−3) windows. For a null result, report only the dimensions and jump counts exhaustively covered."
  }
}
