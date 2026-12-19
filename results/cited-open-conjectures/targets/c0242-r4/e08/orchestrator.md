{
  "action": "deepen",
  "reason": "The unrestricted search through n=512 has not been independently reproduced. An exact integer-lattice sieve can check that range and extend it without assuming reflection, sparse support, or few cuts. It retains every earlier prime constraint once the remaining columns are divisible by that prime.",
  "hypothesis": {
    "idea": "Search profiles from the ends inward, pruning whenever the assigned moment sum cannot be canceled by an integer combination of the remaining columns.",
    "why": "Let v_k = (−1)^k C(n,k)(1,k,k²,k³). Their four sums vanish exactly when the four centered moments vanish. If the assigned sum is b and U is the unassigned interval, every completion requires −b to lie in L(U) = Σ_{k∈U} Z v_k. This tests prime powers and congruences coupling different moments at once. Membership is only a necessary condition; a surviving branch is not a hit.",
    "compute": "Precompute a Hermite normal form basis for each nested L(U), building from the center outward. Fix F(0)=0 by complementation. Peel endpoint blocks, matching half-block sums modulo the next interval lattice while retaining every matching exact sum. At the final block require exact cancellation and nonempty support. Independently check n≤512, then search consecutive n from 513 upward. For any hit, output n, the support, and all four centered moments recomputed directly with full integers."
  }
}
