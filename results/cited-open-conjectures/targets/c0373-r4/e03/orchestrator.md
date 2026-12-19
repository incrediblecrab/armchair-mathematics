{
  "action": "deepen",
  "reason": "The 514 certified rows favor the conjecture, but even at n=1024 the LIS fluctuation scale is only n^(1/6) ≈ 3.17 lattice sites. A limiting-profile test can probe late iterates in this regime more effectively than scanning the next few rows.",
  "hypothesis": {
    "idea": "Test whether a late iterate of the differential log-concavity operator T(f) = (f′)² − f f″ becomes negative for the Tracy–Widom GUE density f = F₂′.",
    "why": "On the edge scale s = (k−2√n)/n^(1/6), the lattice spacing is h = n^(−1/6). For a smooth profile g, g(s)²−g(s−h)g(s+h) = h² T(g)(s) + O(h⁴). A strict negative on an interval would therefore identify an order and a narrow band of k to target, but would not itself certify a finite counterexample.",
    "compute": "Set c₀ = −(log f)″ and iterate cⱼ₊₁ = 2cⱼ − (log cⱼ)″ while cⱼ is positive. A first negative cⱼ signals T^(j+1)(f) < 0 there. Search through j=32 on −20 ≤ s ≤ 40 using high-precision Taylor coefficients from the Hastings–McLeod Painlevé II equation, not numerical finite differences. If a negative interval persists at higher precision, test increasing finite n with k near 2√n+s n^(1/6). Count only an exact finite sign certificate: from the RSK counts, verify aₖ² < aₖ₋₁aₖ₊₁ for a = LʲPₙ."
  }
}
