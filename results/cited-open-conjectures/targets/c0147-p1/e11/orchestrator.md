{
  "action": "deepen",
  "reason": "The evidence favors positivity. The new product formula makes it possible to test a neighboring family at k=2: removing one bottom-corner cell turns the product into an exact subtraction, where cancellation could expose a negative coefficient.",
  "hypothesis": {
    "idea": "Test β=(s+r,s^(v−2),s−1), with v≥3 and s,r≥2. Adding back the missing cell gives ν=(s+r,s^(v−1)), whose only other predecessor is α=(s+r−1,s^(v−1)). Both ν and α are covered by the product formula.",
    "why": "Write C(γ,λ)=[P_γ(Y)]s_λ[(1+q)Y] at t=q² and b_η=[P_ν](p₁P_η). Since p₁[(1+q)Y]=(1+q)p₁(Y), Schur and Macdonald Pieri give b_β C(β,λ)=Σ_{λ⁺}C(ν,λ⁺)/(1+q)−b_α C(α,λ), summing over one-box extensions of λ. Every term on the right is known exactly.",
    "compute": "Start with |β|≤32 and λ≤β of length at most 2v. Evaluate the Pieri identity exactly, multiply C(β,λ) by ∏_{c∈β}[arm(c)+1+2leg(c)], and inspect the resulting polynomial, prioritizing pairs where the subtracted terms have equal leading coefficients. Certify any negative [q^d] independently using (2.1), (1.1), and SSYT basis conversion; a negative intermediate term is not a hit."
  }
}
