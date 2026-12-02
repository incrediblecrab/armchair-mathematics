{
  "action": "deepen",
  "reason": "A triangle quotient can miss negative eigendirections that are visible in the full spectrum. Cycle counts retain information from every eigendirection and can be tested across all K₄-free graphs, rather than one weighted core at a time.",
  "hypothesis": {
    "idea": "For ω=3, seek a low-degree polynomial p that majorizes x₊² and whose trace on A/n is at most 4/9 for every K₄-free graph.",
    "why": "The spectrum of A/n lies in [−1/2,2/3]. Balanced complete tripartite graphs force contact at −1/3, 0 and 2/3, giving exact constraints rather than a numerical fit. For k≥3, tr((A/n)^k) is exactly the homomorphism density of C_k; the second moment is the edge density.",
    "compute": "Try degrees 6 through 8 with p(x)=x²h(x). Enforce h≥0 on [−1/2,0], h≥1 on [0,2/3], h(−1/3)=0 and h(2/3)=1 by interval sum-of-squares constraints. First screen trace inequalities on rationally weighted complete bipartite and tripartite graphs and the logged examples. For surviving degrees, solve jointly for p and a K₄-free flag-algebra certificate of 4/9−tr(p(A/n))≥0, then verify it in exact arithmetic. Failure of the polynomial test is not a counterexample; any graph it identifies must be checked using its actual positive eigenvalues."
  }
}
