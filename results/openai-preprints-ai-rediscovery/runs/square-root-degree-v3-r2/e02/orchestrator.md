{
  "action": "deepen",
  "direction": "notP",
  "reason": "The cubic and quintic searches tested equal-depth composition. Unequal depths can exploit a gadget whose influential coordinates do not occur together in a Fourier monomial. This gives a new counterexample test even for gadgets already ruled out by the unweighted test.",
  "hypothesis": {
    "idea": "Find a balanced Boolean gadget g and nonnegative rational weights u_i such that Σ_i |ĝ({i})|u_i > 1, but Σ_{i∈S} u_i² ≤ 1 for every S with ĝ(S) ≠ 0.",
    "why": "Reflect inputs so the singleton coefficients b_i are nonnegative. Choose λ > 1 close to 1 and positive integer delays k_i with λ^(-k_i) approximating u_i² from below, preserving Σ_i b_i λ^(-k_i/2) > 1. Recursively feed disjoint copies of F_{t-k_i} into g, using dictators for t ≤ 0. Balance gives the exact recurrence a_t = Σ_i b_i a_{t-k_i} for singleton sums, while degrees satisfy d_t ≤ max_S Σ_{i∈S} d_{t-k_i}. Thus d_t = O(λ^t), whereas a_t grows at least as μ^t for some μ > √λ. A finite stage then wins the ordinary balanced-gadget test.",
    "compute": "Compute exact Walsh supports for small low-degree gadgets, starting with asymmetric cubics, the ten-bit quintic and variants of its disjoint flip events. Optimize the linear objective in u subject to the support constraints; use numerical optimization only to locate candidates. For a strict win, certify rational weights exactly, then extract integer delays and a finite stage whose singleton sum squared exceeds its integer degree bound. That certificate avoids formalizing optimization or asymptotics in Lean."
  }
}
