{
  "action": "extremes",
  "reason": "The upper-edge scan keeps U−d fixed. It cannot detect a negative coefficient at d≈xk in the interior, where one exact polynomial can screen an entire interval of slopes.",
  "hypothesis": {
    "idea": "Test whether the large-k interior profile becomes negative, or vanishes at a slope where lower-order terms decide the sign.",
    "why": "Write [P_mu(t)]J_lambda(q,t)=(1−t)^v Σ_i q^i g_i(t), removing the maximal common power, and set R=|lambda|−v. For R>0 and noninteger x, the limit of A(k,⌊xk⌋)/k^(R−1) is H(x)=Σ_{i<x} g_i(1)(x−i)^(R−1)/(R−1)!, by binomial extraction. A negative interval therefore gives a rational slope guaranteed to produce a finite witness.",
    "compute": "Start with the two repeated-row pairs, then short dominance intervals in degrees 10–12. Determine the sign of H exactly between consecutive integer slopes. On a negative interval choose rational x and take k through multiples of its denominator until exact extraction gives A(k,xk)<0. At integer knots test d=ik+s for fixed offsets on both sides using the full binomial sum; if H vanishes on a whole interval, inspect the next asymptotic term. Independently recompute any negative (lambda,mu,k,d) before reporting it."
  }
}
