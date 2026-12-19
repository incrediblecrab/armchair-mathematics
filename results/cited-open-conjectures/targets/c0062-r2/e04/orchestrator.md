{
  "action": "deepen",
  "reason": "Rectangular complementation can turn the certified entries through size 12 into exact tests through size 132 without building another Macdonald matrix. It targets a specific failure mechanism: division by a positive hook factor can expose a negative coefficient that multiplication had masked.",
  "hypothesis": {
    "idea": "Search the minimal rectangular complements of all 5,763 certified pairs. Prioritize complements of size at least 13 for which the source hook factors do not all cancel against the complement hook factors.",
    "why": "Take N=ℓ(μ), w=λ₁ and ρ*=(w−ρ_N,…,w−ρ₁), padding with zeros. In N variables, multiplying Pρ(x⁻¹) by (x₁⋯x_N)^w gives Pρ*(x) for both Macdonald and Hall–Littlewood P. Thus the monic transition coefficient is unchanged. For the normalized integral coefficient C, this gives C_{λ*,μ*}=C_{λ,μ} H_{λ*}/H_λ, where H_ρ=∏_{s∈ρ}[k a(s)+ℓ(s)+1]_t. The minimal rectangle suffices: enlarging it adds full rows or columns to the complement, multiplying C only by additional positive t-integers.",
    "compute": "Cancel identical arm–leg factors first; if no denominator remains, positivity follows for every k from the existing certificate. For the remaining pairs form the exact bivariate numerator A_{λ*,μ*}=A_{λ,μ} c_{λ*}/c_λ, with c_ρ=∏_{s∈ρ}(1−q^{a(s)}t^{ℓ(s)+1}). Use exact division, then the existing finite-k and band/gap checks. Report a counterexample only with explicit λ*, μ*, k, d and a negative coefficient of t^d in A_{λ*,μ*}(t^k,t)/(1−t)^{|λ*|}; verify that coefficient by a second finite-variable basis conversion."
  }
}
