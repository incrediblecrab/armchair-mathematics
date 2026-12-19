{
  "action": "team",
  "reason": "Size 16 is the first possible failure. Test it exhaustively, but also test two families where the size can grow without building a larger transition matrix. This distinguishes evidence about small size from evidence about shape.",
  "hypothesis": {
    "idea": "Test three possible first failures: a strict dominance pair at size 16, a nonrectangular width-three source, and a pair with dominance excess exactly three at every proper prefix.",
    "why": "The rectangular tests do not cover a width-three source whose conjugate has three distinct parts. The constant-excess family probes a different regime: its dominance interval has at most 64 partitions regardless of size, since each intermediate partition has only four choices for each of its first three prefix sums.",
    "compute": "1. At size 16, remove prefix and column reductions; use complements only when the hook ratio certifies positivity. Cross-check the remaining entries at k=2,3 by Gram–Schmidt, then apply the all-k band/gap certificate. 2. Take λ′=(m+a+b,m+b,m) for 6≤m≤16 and 1≤a,b≤3. Test every strictly dominated target μ=(2^u,1^{|λ|−2u}) satisfying the strict prefix conditions at k=2,3,4,6. Use the three-variable constant term with Pλ′(t,t^k)=(x₁x₂x₃)^m P_(a+b,b)(t,t^k), dividing by its squared norm rather than the rectangular norm. 3. For λ=(r+3,r,r−3), μ=(r,r,r−3,3), test 6≤r≤24 by exact conversion on the dominance interval, starting at k=2,3,5. For any negative coefficient, report (λ,μ,k,d) and independently recompute [t^d]Cλμ(k); a negative forward difference is not a counterexample."
  }
}
