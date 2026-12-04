[
  {
    "idea": "Certify two simple critical zeros in a single box using a quadratic discriminant, without isolating either zero separately.",
    "why": "In the coordinate w = (ρ−1/2)/i, reflection becomes conjugation. If a conjugation-invariant box contains exactly two roots u,v counted with multiplicity, then 2(u²+v²)−(u+v)² = (u−v)². This is zero for a double root, negative for a nonreal conjugate pair, and positive precisely for two distinct real roots.",
    "compute": "First prove this trichotomy in Lean for a conjugation-invariant multiset of cardinality two. Then test the box 13 ≤ Re w ≤ 22, |Im w| ≤ 1/4. For F(w) = ζ(1/2+iw), enclose the boundary moments p_j = (2πi)⁻¹∮(w−17.5)^j F′(w)/F(w) dw for j = 0,1,2, certifying boundary nonvanishing before division.",
    "progress_signal": "An enclosure 3/2 < p₀ < 5/2 forces p₀ = 2 by integrality; a positive lower bound for Re(2p₂−p₁²) then certifies two actual simple critical zeros. A density proof would require a lower bound on the number of disjoint boxes passing both tests."
  },
  {
    "idea": "Bound the denominator unconditionally using a period-four second difference of the zeta Dirichlet series.",
    "why": "For Re s > 1, G(s) = (1−2⁻ˢ)(1−2¹⁻ˢ)ζ(s) is the sum of blocks a⁻ˢ−2(a+1)⁻ˢ+(a+2)⁻ˢ with a = 4k+1. Two integrations of the second derivative bound each block by |s(s+1)|a⁻³ᐟ² on Re s ≥ −1/2. This gives polynomial growth across the entire critical strip without a Hadamard product, and neither multiplier vanishes inside the strip.",
    "compute": "Formalize the block identity and the summable bound first. At 2+in prove |G| ≥ 3/32 using |ζ(2+in)| ≥ 1/4. Apply Jensen on the disk of radius 5/2 there: its inner disk of radius 9/4 contains every strip zero with |Im ρ−n| ≤ 1/2, each contributing at least its multiplicity times log(10/9).",
    "progress_signal": "The first check is a uniform quadratic bound for G on each outer disk. Summing the resulting slab bounds targets the explicit eventual inequality zeroCount T ≤ 20 T log T, since 2/log(10/9) < 20. This controls the denominator only."
  },
  {
    "idea": "Detect simplicity by weighted occupation near level zero of the real Hardy function, taking the level width to zero at fixed height.",
    "why": "For a real analytic F on a compact interval with nonzero endpoints, set J_q(h) = (2h)⁻¹∫_{|F|≤h}|F′|^q. For q = 2,3 the target limits are A = Σ|F′(r)| and B = Σ|F′(r)|² over simple roots. Multiple roots contribute zero. Cauchy–Schwarz then gives A² ≤ S B for the simple-root count S, with no division when B = 0.",
    "compute": "Start with F(t) = t^m on [−1,1], m ≥ 1. Put h = v^m for 0 < v < 1 and prove the exact formula J_q(v^m) = m^q v^((q−1)(m−1))/(q(m−1)+1), using only integer powers. Next split a general analytic root into its two monotone sides and apply change of variables on each.",
    "progress_signal": "The monomial identity checks the normalization and distinguishes simple roots from every higher order. The compact-interval limit would reduce a positive κ to quantitative lower control of A and upper control of B for the Hardy function. Fixed-width numerical occupation estimates do not establish those limits or improve the verified κ = 0."
  }
]
