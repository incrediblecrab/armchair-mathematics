{
  "action": "deepen",
  "reason": "Adding a binary point supported on several spike legs changes which flats contain it, unlike freely enlarging one hyperplane. This tests a different base polynomial while retaining an exact one-parameter relaxation family.",
  "hypothesis": {
    "idea": "Extend the rank-r binary spike by w=e₁+⋯+e_k, then relax h surviving odd transversal circuit-hyperplanes. Search for a specific (r,k,h) whose gamma polynomial has a nonreal root.",
    "why": "An odd transversal with shift vector a survives exactly when a·w=1. Together with a·v=1, this leaves 2^(r−2) choices. Each relaxation adds the same Eulerian gamma polynomial Γ_r, so the entire range is G_h=G₀+hΓ_r. The new calculation is G₀, not a separate flat enumeration for each h.",
    "compute": "Start at r=5 and test 2≤k≤⌊r/2⌋; flipping one leg inside and one outside the support of w gives an isomorphism exchanging k and r−k. Encode subsets by the counts of empty, unshifted-only, shifted-only and doubled legs in each block, plus membership of w. Test one representative per type for flatness by binary rank, count containing flats by multinomial coefficients, and compute G₀ by incidence inversion. Try common rational separators at h=0 and h=2^(r−2). If that fails, partition the h-range at the real zeros of the discriminant of G_h and test an integer in each occupied interval, checking integral boundary values separately. Nominate only an explicit integer triple with its exact polynomial and a Sturm certificate, independently recomputed from the defining kernel."
  }
}
