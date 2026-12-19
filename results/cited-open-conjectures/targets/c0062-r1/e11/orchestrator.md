{
  "action": "team",
  "reason": "The evidence favors positivity. Size 14 is the first unresolved size, but two larger families offer specific places to look for cancellation that a size-14 census cannot detect.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a size-14 failure, a sign change when long-tail layers exchange order, and a negative coefficient in the first untested three-layer collision.",
    "why": "The census tests every degree and parameter at one size. The family tests reach larger sizes while targeting degrees where negative contributions are known to occur in individual layers.",
    "compute": "1. Run the exact quotient and all-k chamber tests for every strict dominance pair at size 14. 2. For the long-tail numerator F, locate crossings ik+b+jx=i'k+b'+j'x of opposite-sign terms in the comparable-growth region. Test the nearest integer k on either side and at equality, splitting x into residue classes as needed. Restore all positive factors before reporting a negative. 3. For p=1,2,3 and 0≤r<k, test [t^(2k+r)]C₃+[t^(k+r)]C₄+[t^r]C₅, the full coefficient at d=5k+r. In every branch, require an explicit (λ,μ,k,d) and independently verify its negative coefficient by (4.2); a negative Newton difference alone does not count."
  }
}
