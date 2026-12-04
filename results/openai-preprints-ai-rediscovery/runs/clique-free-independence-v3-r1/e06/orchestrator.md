{
  "action": "deepen",
  "reason": "Pursue P through vertex sampling. Varying the sampling rate gives a constraint on all maximum independent sets simultaneously, unlike the marked-link estimates for one random independent set.",
  "direction": "P",
  "hypothesis": {
    "idea": "For a D-regular graph, let S_p retain vertices independently with probability p, let a(p) be the expected independence number of G[S_p], and let C_p be the intersection of its maximum independent sets. Target E|C_p| ≥ c_r n/D on a positive fraction of logarithmic scales in [1/D,1/2], not at every scale.",
    "why": "The exact identity p a'(p) = E|C_p| follows because adding a vertex increases the independence number exactly when it belongs to every maximum set after addition. Integration against dp/p would give P via regularization. Conversely, in a counterexample sequence, E|C_p| = o(n/D) on most logarithmic scales.",
    "compute": "Prove the identity first. At a scale with small expected intersection, fix a sampled maximum set I. Each v in I outside C_p admits a connected exchange containing v: take the component of v in the symmetric difference with a maximum set omitting v. Its two sides have equal size and a perfect matching. For r=4, test whether triangle-free neighborhoods force many such exchanges to be destroyed by further random thinning, creating essential vertices at the next scale."
  }
}
