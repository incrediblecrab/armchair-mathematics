{
  "action": "extremes",
  "reason": "A prime fails exactly when its survivor count is zero. Measuring that count for small primes tests the conjecture directly and distinguishes a near miss from a counterexample.",
  "hypothesis": {
    "idea": "Search for the smallest prime at which the zero sets of the allowed Q_r cover every quadratic nonresidue.",
    "why": "The Legendre recurrence gives an exact, division-free test: S_r(c)=r!Q_r(c) has the same zeros as Q_r(c) because r<p.",
    "compute": "For each odd prime p≤1000, enumerate c with c^((p−1)/2)=−1 mod p. Start S_0=S_1=1 and iterate S_(r+1)=(2r+1)t_r S_r−r²S_(r−1) mod p, where t_r=c for odd r and 1 for even r, stopping at index (p−1)/2 inclusive. Record the first zero index for each c, or mark it as a survivor. Report the smallest survivor counts and fractions. Then extend through p≤20000, stopping each prime at its first survivor. For any zero-survivor prime, retain the full (c,r) table for independent verification."
  }
}
