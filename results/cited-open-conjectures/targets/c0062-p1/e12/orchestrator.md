{
  "action": "deepen",
  "reason": "Test sources of width at most three, rather than adding one more degree to the three-row search. A determinant shift reduces every such pair to a three-variable calculation with a two-row input. Each reduced pair also tests an infinite family: restoring the shift multiplies the normalized coefficient only by positive t-integers.",
  "hypothesis": {
    "idea": "Search every reduced pair of size at most 20 in the expansion of a two-row q-Whittaker polynomial into three-variable Macdonald polynomials, for every k. This reaches tall sources and targets not covered by the degree-15 block.",
    "why": "Set ρ=μ′ and σ=λ′. Dual Cauchy gives Aλμ=c′σ(t,q)[Pσ(Y;t,q)]Wρ(Y;t). Dominance gives σ₃≥ρ₃. In three variables, subtracting (s,s,s), s=ρ₃, from both indices preserves the monic connection coefficient because both polynomials shift by (y₁y₂y₃)^s. At q=t^k, the normalized hook factor gains exactly one positive [arm+1+k·leg] for each restored cell. Thus a shifted pair cannot be the first source of a negative coefficient.",
    "compute": "Enumerate ρ=(a,b,0) with a+b≤20 and every dominated σ of length at most three. Expand Wρ(Y;t)=Pρ(Y;t,0) in Pσ(Y;t,q) by exact triangular elimination, multiply by c′σ(t,q), and apply the finite-k and Newton-chamber tests to the resulting numerator. A negative Newton difference is not a failure: require explicit λ=σ′, μ=ρ′, k, d and independently recompute the negative [t^d] in the original Hall–Littlewood basis."
  }
}
