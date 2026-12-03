{
  "action": "extremes",
  "reason": "At k=2, the previous zero family identifies a support boundary. Test just inside it: pairs where only a few terms survive, with opposite signs. An exact matching formula makes this practical for Schur targets of length six through eight, beyond the five-variable search.",
  "hypothesis": {
    "idea": "A negative coefficient may occur when a second matching of opposite sign first becomes feasible. Rank four is a useful next regime: there are only 105 perfect matchings of eight exponents.",
    "why": "In r variables, Macdonald Cauchy at t=q² expresses the target through the finite Macdonald pairing of P_μ(Y) with s_λ[Y+qY]. In the Schur alternant, group the variables as (y₁,qy₁,…,yᵣ,qyᵣ). The finite Macdonald weight cancels all cross-pair denominator factors. Summing the two orientations of each pair leaves a signed matching sum; normalizing by the λ=μ sum removes the common scalar because [s_μ]P_μ=1.",
    "compute": "Take r=4, ℓ(μ)=4, pad λ to eight parts, and set a_i=λ_i+8−i. For each matching M into pairs (i,j) with i<j, form the four exponents γ=(a_i+a_j−7) and add sgn(M)·∏(q^{a_j}−q^{a_i})·[Y^γ]P_μ(Y;q,q²) to T_{μλ}; sgn(M) is the sign of the concatenated pairs. Discard matchings with a negative exponent or sort(γ) not dominated by μ. The desired polynomial is T_{μλ}/T_{μμ} times ∏_{c∈μ}(1−q^{arm(c)+2(leg(c)+1)})/(1−q)^{|μ|}. Check the formula against (2.1) in small sizes first. Then sweep by increasing size, prioritizing λ of length 6–8 with two to six feasible matchings of mixed sign. Expand the exact quotient: only a negative coefficient at an explicit degree counts, and any hit should be recomputed independently from (2.1) and (1.1)."
  }
}
