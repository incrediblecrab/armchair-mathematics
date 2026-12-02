{
  "action": "team",
  "reason": "Three exact searches cover different ways positivity could fail. In particular, testing only in ℓ(λ) variables misses every Schur coefficient indexed by a longer partition.",
  "hypothesis": {
    "idea": "Test in parallel: (1) minimum-gap staircases λ=(2r−1,2r−3,…,1), where alternant terms most readily cross; (2) admissible λ in increasing size, targeting μ with ℓ(μ)>ℓ(λ); (3) endpoint obstructions, looking for |[s_μ]P_λ(1)|>[s_μ]P_λ(−1).",
    "why": "For f(t)=[s_μ]P_λ(−t), nonnegative coefficients force |f(−1)|≤f(1). In n=ℓ(λ) variables the endpoints are inexpensive: P_λ(1)=m_λ and P_λ(−1)=s_{λ−ρ}s_ρ, with ρ=(n−1,…,0), by the strict-partition alternant formula.",
    "compute": "For the staircase and endpoint searches, expand x^λ∏_{i<j}(x_i+t x_j). Discard monomials with repeated exponents; sort each remaining exponent vector decreasingly to μ+ρ and accumulate its sorting sign by t-degree. For the longer-μ search, invert the unitriangular Kostka–Foulkes matrix degree by degree and substitute −t, avoiding finite-variable truncation. Return an explicit (λ,μ,k) and the exact negative coefficient [t^k s_μ]P_λ(−t) for independent verification."
  }
}
