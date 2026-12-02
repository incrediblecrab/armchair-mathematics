{
  "action": "team",
  "reason": "Start with an exhaustive small-shape baseline and two structured searches that can reach larger sizes. Restrict to connected shapes: the counting polynomial factors over components, so a smallest counterexample must be connected.",
  "hypothesis": {
    "idea": "Test three regimes in parallel: (1) all connected skew shifted shapes in successively larger staircases; (2) shapes with one maximal cell, many minimal cells, and a long first row, starting with λ=(a+r,a+r−1,…,a+1) and μ=(2r−2,2r−4,…,2) for a≥r≥2; (3) thin connected ribbons with alternating short and long runs, testing both diagonal-touching and off-diagonal placements.",
    "why": "The exhaustive search makes no structural assumption. The second family tests whether many branches merging toward one maximum produce a negative low-degree coefficient; ribbons test repeated branching without a thick interior.",
    "compute": "For n cells, compute Ω(t)=|ShPP_{λ/μ}(t−1)| at t=0,…,n by counting chains μ=ν₀⊆⋯⊆νₜ=λ of strict partitions, with equality allowed. Each filling corresponds to the chain of its sublevel sets. Recover the exact polynomial as Σₖ ΔᵏΩ(0) binom(t,k) and inspect every monomial coefficient. For any negative coefficient, retain λ, μ, the degree, the exact coefficient, and the forward-difference vector as a reproducible certificate."
  }
}
