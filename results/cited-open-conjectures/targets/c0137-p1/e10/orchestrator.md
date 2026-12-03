{
  "action": "deepen",
  "reason": "Target equal-totient reciprocal sextic divisors. The obstacle is a conjugate on the unit circle, where the previous resultant lower bound fails. Using both indices gives a way around it: that conjugate cannot be arbitrarily close to primitive roots of two distinct orders at once.",
  "hypothesis": {
    "idea": "Every monic reciprocal non-cyclotomic irreducible sextic F allowed by the annulus admits an effective cutoff on the common totient D. Search below each cutoff for an exact divisor.",
    "why": "Such an F has exactly one unit-circle pair z and its conjugate: off-circle roots occur in quartets, real roots are excluded, and Kronecker rules out three unit-circle pairs. Primitive nth and mth roots are separated by chord distance at least 4/(nm). Thus for one t in {n,m}, z is at distance at least 2/(nm) from every primitive t-th root. For that same t, divisibility of the sum by F gives |Res(F,Φ_t)| ≤ 64, including odd doublings.",
    "compute": "Enumerate F via its cubic trace polynomial. Set A_t = Σ 1/|Φ_t′(ζ)| over primitive t-th roots. Partial fractions give |Φ_t(z)| ≥ 2/(nm A_t) for the separated order. Bound A_t explicitly by differentiating the Möbius product at ζ; A_t ≤ (2t)^(2^(ω(t)−1)) suffices initially. Combine this squared lower bound with the off-circle quartet's M(F)^D growth. Since t ≤ 2D² and 2^ω(t) ≤ √(8D), the log loss is sublinear. Tighten each cutoff using the actual divisor products, then bucket exact residues Φ_t mod F by totient and match opposites. For any hit, divide the original sum, strip cyclotomic factors with multiplicity, and report a split only if two positive-degree factors remain."
  }
}
