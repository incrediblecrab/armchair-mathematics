{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the large-k upper edge admits an exact test using only Hall–Littlewood polynomials. Unlike the earlier lower-edge search, this tests a specified coefficient at arbitrarily large k without computing a Macdonald transition matrix.",
  "hypothesis": {
    "idea": "Test mixed shapes with long tails of ones. At q=0 the integral-form factor b_λ(t) cancels ℓ(λ) powers of 1−t, so adding ones increases the size without increasing the remaining denominator exponent n−ℓ(λ).",
    "why": "Put D=k·n(λ′)+n(μ) and H̃_μ(t)=t^{n(μ)}Q′_μ(t⁻¹). Simultaneous inversion of the Macdonald parameters gives t^D C(t⁻¹)=t^{−n(λ)}⟨J_λ(t^k,t)/(1−t)^n,H̃_μ(t)⟩. Since H̃_μ(t) is polynomial and J_λ(t^k,t)≡b_λ(t)P_λ(t) mod t^k, for k>n(λ)+j the exact coefficient [t^{D−j}]C equals [t^{n(λ)+j}] b_λ(t)⟨P_λ(t),H̃_μ(t)⟩/(1−t)^n. A negative value is therefore a finite-k certificate, not an asymptotic sign.",
    "compute": "Cross-check the identity on the existing census, then test λ=(a,b,c,1^s) with 4≤a≤7, 2≤c≤b≤4, s∈{4,8,16}, every dominated μ, and 0≤j≤32. Use the Kostka–Foulkes matrix K: the pairing is Σ_η (K(t)⁻¹)_{λη} t^{n(μ)}K_{ημ}(t⁻¹). Only μ≤η≤λ with n(η)−n(λ)≤j can contribute. For any negative, take k=n(λ)+j+1 and independently verify degree D−j by dual inversion."
  }
}
