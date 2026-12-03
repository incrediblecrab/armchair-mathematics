{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the large-n tests near k=0.586n do not cover the upper-tail scale k=c√n. There is a way to test this regime without computing full rows: bound each LIS count by an exact one-point probability with a combinatorial error bound.",
  "hypothesis": {
    "idea": "For n=m² and k near 3.5m, 4m, or 5m, the ratio gap continues to grow by at least 3/2 per step until protection. Test this at powers of two m≥64.",
    "why": "For the RSK shape λ, let U be the probability that λ_i−i=k−1 for some i. Then 0≤U−P_{n,k}/n!≤binom(n,t)·Catalan(t)/t!, where t=2k+2. Indeed, any excess event has i≥2, hence λ₂≥k+1. Greene's theorem then gives a t-element subsequence covered by two increasing subsequences; only Catalan(t) of the t! possible patterns qualify.",
    "compute": "Compute U exactly as Σ_{s=k}^n (−1)^(s−k) binom(n,s) binom(2s−1,s−k)/s!, from the diagonal poissonized Plancherel kernel. Check the formula against small hook-count rows first. Propagate rational intervals for P_{n,k}/n! through L on shrinking windows until the center is protected or a sign is unresolved. Record the smallest certified gap-growth factor. If an interval suggests a negative iterate, recompute its dependency window by exact counts; neither growth below 3/2 nor an interval straddling zero is a counterexample."
  }
}
