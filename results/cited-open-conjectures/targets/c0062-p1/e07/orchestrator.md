{
  "action": "deepen",
  "reason": "For (10,5) → (5,5,5), the bottom coefficient at k=2 is just 1 after large cancellations. The rectangular target is minimal among size-15 partitions of length at most three, so the same triangular elimination also yields every other three-variable target for this source.",
  "hypothesis": {
    "idea": "Test whether the cancellation that leaves the bottom coefficient positive at k=2,3,4 produces a negative coefficient at another k or for a neighboring target.",
    "why": "The sampled rectangular coefficients have support [5k,55k+15]. The upper endpoint is known for all k, but it does not control signs near the lower endpoint.",
    "compute": "Compute A_mu(q,t)=[P_mu(t)]J_(10,5)(q,t) exactly in three variables. First reproduce the rectangular checkpoint [t^10]C=1 at k=2. Then apply the finite-k division and all-k chamber test to each target, starting with (5,5,5). A negative Newton coefficient is inconclusive: report a counterexample only after finding explicit mu,k,d with [t^d]C<0 and verifying it by an independent Hall–Littlewood constant-term conversion."
  }
}
