{
  "action": "deepen",
  "reason": "The evidence favors positivity. A dominance equality may explain it for an infinite class of pairs and narrow the size-13 search to shapes that cannot inherit positivity from smaller ones.",
  "hypothesis": {
    "idea": "Split λ=(α,β) and μ=(γ,δ) after row r wherever |α|=|γ|, allowing empty tails. Set b=λ_r and subtract b from each of the first r parts of α and γ to obtain ᾱ and γ̄. Writing C_k(λ,μ) for the normalized coordinate, test the exact factorization C_k(λ,μ)=C_k(ᾱ,γ̄) C_k(β,δ) ∏_{s∈(b^r)}[k arm_λ(s)+leg_λ(s)+1]_t, with the rectangle at the upper left of λ.",
    "why": "In two alphabets X,Y with exactly r variables in X, the component of maximal X-degree should be P_α(X)P_β(Y) for both monic Macdonald and Hall–Littlewood polynomials. Comparing that component factors the monic transition coordinate. Removing the common rectangle in X then leaves precisely the displayed positive hook factors.",
    "compute": "Prove the maximal-degree identity by horizontal-strip branching and check the factorization against the stored exact F data. If it holds, a smallest counterexample must have ℓ(μ)>ℓ(λ) and strict dominance at every proper prefix through ℓ(μ)−1. Run the all-k lattice certificate on those remaining size-13 pairs; if a Newton coefficient is negative, evaluate A(k,d) itself before treating it as evidence."
  }
}
