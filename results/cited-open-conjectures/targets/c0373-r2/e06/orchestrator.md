{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Filling the gap from n = 1283 to 1567 would locate a barrier-crossing threshold, but the open edge stencil at n = 262400 tests something the shoulder computations and limiting-density tests do not: the sign of the finite-n iterates when 2√n is nearly halfway between integers.",
  "hypothesis": {
    "idea": "At n = 262400, test whether any center k = 1026–1029 develops q > 1 before it reaches the protective 3/8 barrier, through depth 10.",
    "why": "The update depends on both neighboring ratios, so a smooth limiting profile does not certify the sign on this lattice stencil. Only the initial counts at k = 1015–1040 are needed for all four depth-10 ratios.",
    "compute": "Enclose p_k = P_{n,k}/n! = n![z^n](D_k-D_{k-1}) by an M-point roots-of-unity filter on |z| = n using interval arithmetic. After normalization, the filter overestimates p_k by at most the sum of n! n^(r-n)/r! over r ≥ 0, r ≠ n, r ≡ n mod M. Start with M = 16384. Bound omitted angles θ using |D_k(n exp(iθ))| ≤ exp(n cos²(θ/2)), from the unitary integral. Propagate outward-rounded q intervals inward, increasing precision or M if a sign is undecided. If a lower endpoint exceeds 1 in a positive stencil, reconstruct that stencil by exact Gessel coefficients and certify the negative L entry. Otherwise report only the centers and depths certified."
  }
}
