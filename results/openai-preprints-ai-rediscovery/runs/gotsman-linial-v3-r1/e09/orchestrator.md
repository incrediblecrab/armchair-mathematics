{
  "action": "deepen",
  "reason": "Target any fixed number of quadratic spikes above a high-rank residual. The one-spike argument can potentially be iterated: once a spike has compressed operator norm O(1/√n), absorb it into the residual. This avoids having to match several loading vectors simultaneously.",
  "direction": "bound",
  "hypothesis": {
    "idea": "After deleting the tested coordinate, match for the first spike only. Reveal pair statuses and agreeing signs, leaving fresh independent signs. Repeat on those signs for the next compressed loading, choosing each matching from previously revealed data only.",
    "why": "At each round the cross-energy lower bound need only hold for the residual plus the spike being absorbed, not for the full quadratic. The remaining spikes stay rank one under compression. For fixed r, a constant-factor loss of residual energy per round is tolerable.",
    "compute": "Prove a conditional induction tracking residual Frobenius energy, operator norm, and the second moment of the induced affine term. Use the cross-energy variance estimate to charge failed rounds O_{K,r}(1/n) probability per tested edge. Preserve E[u²+‖g‖²] for the edge increment under adaptive conditioning, then apply the affine wedge after the last round. The target is I ≤ C(K,r)√n, not a uniform-in-r claim."
  }
}
