{
  "action": "deepen",
  "reason": "Search for biased amplification that scalar response derivatives miss. Different input coordinates can transmit singleton coefficients with opposite signs: those cancel in the diagonal derivative, but their absolute contributions survive on disjoint child blocks. A fresh selector can also make the output bias stationary without either branch having a fixed point.",
  "direction": "notP",
  "hypothesis": {
    "idea": "For a Boolean bit gate g, let q_g(p) be its output-one probability on independent Bernoulli(p) inputs and let M_g(p) be the sum of the absolute coordinate partial derivatives of its multilinear probability response at (p,…,p). Seek two gates g,h of degree at most d and a selector probability λ with λq_g(p)+(1−λ)q_h(p)=p but λM_g(p)+(1−λ)M_h(p)>√d.",
    "why": "Give the two branches disjoint banks of recursive children. At stationary bias, the absolute singleton mass on bottom-level inputs then multiplies by the displayed gain at each level, while degree satisfies D_next ≤ d·D+r for an r-bit selector. Reflecting raw input coordinates converts absolute singleton mass into a lower bound on singletonSum. Neither cancellation between branches nor selector degree destroys a strict exponential gap.",
    "compute": "Start with the known nonmonotone cubic and quartic gates, their restrictions and input sign flips, including gates rejected by scalar-derivative screens. At each dyadic p, compute (q,M) exactly from conditional-probability differences and inspect the upper convex hull at q=p; only two gates are needed. Prefer an exact dyadic selector witness. If only λ is nondyadic, certify a strict gain on a neighborhood and bound the selector precision needed to keep k iterates there."
  }
}
