{
  "action": "deepen",
  "reason": "The kernel equation gives an exact recurrence on smaller shapes. It lets us test whether positivity survives the lower and upper boundary contributions separately, rather than only after they are added.",
  "hypothesis": {
    "idea": "For a connected skew shifted shape P with top-right mark e, the lower and upper boundary sums are each nonnegative on [0,1]. Define D_min(P) as the sum of (-1)^(|S|+1) K_{P\\S} over nonempty subsets S of the minimal cells excluding e; define D_max analogously.",
    "why": "Multiplying the logged Sylvester equation on the left by A⁻¹ and on the right by B⁻¹ gives K_P = x D_min(P) + (1−x) D_max(P) for connected |P|>1. This follows because an interval of the ideal lattice has Möbius value (−1)^|S| when its difference S is an antichain, and zero otherwise. The singleton kernel is 1; disconnected marked shapes have zero kernel by tensor factorization.",
    "compute": "Cross-check the recurrence against the logged seed kernels, then test the two sums separately in increasing outer width through 12. Use nonnegative Bernstein coefficients as a fast certificate; if that test fails, use exact root isolation to decide the sign on [0,1]. Save the smallest failure of separate positivity and identify which simultaneous deletions cause it. Only if K_P itself is negative on an open interval, concentrate a hook weight there and verify the resulting finite shape by an independent exact chain sum."
  }
}
