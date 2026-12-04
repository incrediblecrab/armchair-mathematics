[
  {
    "idea": "Look for nonisomorphic ends whose radii match only after a long path is attached. Deliberately require their detached Perron roots to differ by at least 1/50.",
    "why": "The earlier radius screen compares isolated branches. An end with substantial Perron mass at its attachment vertex gains more from a path than one with little mass there. Two ends rejected by the detached-radius screen can therefore support nearly identical localized eigenvalues on a long connector.",
    "compute": "Enumerate rooted trees H of orders 6–10 with root a of degree at least two. For each, isolate its semi-infinite-path eigenvalue z, if present: solve χ_H(z) = q χ_(H−a)(z), z = q + 1/q, 0 < q < 1, z > ρ(H), by clearing powers of q and using Sturm counts. Among pairs passing the detached-root separation test, take the 64 with smallest certified upper bounds on their dressed mismatch. Join their roots by L = 3–20 edges, retaining orders 22–40. Use the leaf-deletion recurrence and multiplicity-aware Sturm isolation on each resulting tree.",
    "progress_signal": "Report the closest dressed pair, its detached mismatch, and its best finite-L gap ratio. A hit requires the two rooted edge lists and L, with a dyadic upper bound on the resulting gap strictly below the lower bound for every legal same-order comet; one smaller comet excludes a candidate."
  },
  {
    "idea": "Test a periodic comb with at least five equally spaced hubs, where the top two eigenvalues belong to a band of many interacting modes rather than an isolated pair.",
    "why": "In a chain of m identical sites, the two largest path eigenvalues differ by order 1/m². That offers a distinct way to narrow the gap. The cost is a shorter distance between hubs at fixed order; this family tests that tradeoff exactly.",
    "compute": "Place m ≥ 5 hubs at positions d, 2d, ..., md on the path with vertices 1 through (m+1)d−1, and attach k ≥ 3 leaves to each hub. Test every d ≥ 1 with 22 ≤ n = (m+1)d−1+mk ≤ 199: fewer than 4,000 triples. With the paper's path polynomials, put F(z) = (z−k/z)p_(d−1)(z)−2p_(d−2)(z). Eliminating leaves and path interiors shows that the eigenvalues above 2 are exactly the roots of p_m(F(z)) there. Clear denominators and isolate the largest two by Sturm counts; both exist since F(2) = 2−kd/2 < 2cos(2π/(m+1)).",
    "progress_signal": "Return the best (m,d,k) with a certified gap-ratio interval. A lower endpoint above one for the family minimum rules out this many-hub mechanism throughout the window; an upper endpoint below one against every comet certifies a counterexample."
  },
  {
    "idea": "Test whether an exception at orders 175–199 can hide just below an integer squared branch radius, where the floor in the paper's defect bound gives the weakest exclusion.",
    "why": "The evidence so far favors the conjecture. Unlike another shape search, an order-specific version of Lemma 6.5 can exclude every tree at an order. It retains the integer jump discarded in the uniform threshold proof.",
    "compute": "For each n, get a tight dyadic upper bound U from one good comet. Cover x = 1/q by rational intervals [s,t] in [17/16,15]; Lemma 5.1 and R² ≤ n−1 justify this range. Set b = max(2,s+1/s−U), j = floor(b²), and e = 4 if b > 4, otherwise 0. A counterexample would have a noncomet minimizer with β ≥ b, both N_i ≥ j, and E ≥ e by Theorem 6.7. Discard the interval if M = n−2j−e < 0; otherwise Lemma 6.5 gives the rational lower bound g ≥ b(b−1)(1−s^−2)² / ((n−2b−2)t^M). Discard when this is at least U. Bisect only surviving intervals, prioritizing floor jumps.",
    "progress_signal": "A finite discarded cover certifies an entire order without tree enumeration. For any unresolved order, report the surviving rational intervals and floor values as targets for construction, not as counterexamples."
  }
]
