[
  {
    "idea": "Test for a denominator of 7^8 at (g,p,n)=(21,7,8), starting with exponents (3,3,3,3,3,3,3,47).",
    "why": "The conjecture predicts exponent 7, while the Minkowski bound allows 8. The genus-lowering term in the Liu–Xu n-point recursion divides by 2g+n−1=49. A genus-20 coefficient with denominator divisible by 7^6 could therefore reach 7^8 if the other terms do not cancel it.",
    "compute": "Use memoized exact DVV recursion on the 120 sorted profiles (a₁,…,a₇,68−Σaᵢ) with 2≤a₁≤⋯≤a₇≤5. Every profile has the required total degree 68. Record 7^8 times each integral modulo 7.",
    "progress_signal": "One nonzero residue, reported with its exponent tuple, certifies ν₇(D₂₁)=8. All residues zero rules out this family, not the genus."
  },
  {
    "idea": "Test whether repeated τ₅ insertions accumulate excess factors of 5 in Iₘ=⟨τ₄τ₅^(m−1)⟩ at m=10,25,37.",
    "why": "The KdV string polynomial R₅ already has a factor of 5 in the denominator of its leading term u^5/120. Repeated insertions test whether such factors survive after restoring the marking factorial. The genera g=(4m+2)/3 are 14,34,50; at genus 50 the conjectured exponent is 25 but the Minkowski bound is 31.",
    "compute": "With x=t₀ and t=t₅, solve u=x+tR₅[u] through t^36. Use R₀=1, Rₖ[0]=0 for k>0, and (2k+1)∂ₓRₖ₊₁=(2u∂ₓ+uₓ+ℏ²∂ₓ³/4)Rₖ. Extract Iₘ=((m−1)!/m)[t^(m−1)ℏ^(2g)]R₆[u] at x=0. The division by m comes from the string equation ⟨τ₀τ₅^m⟩=mIₘ.",
    "progress_signal": "A reduced denominator with 5-adic exponent greater than 7, 17, or 25 for the respective m is a counterexample. The valuation of the raw series coefficient is not a certificate."
  },
  {
    "idea": "Test for a downward failure at (g,p)=(15,11): every admissible denominator might divide 11² locally rather than requiring 11³.",
    "why": "Here the Minkowski bound is exactly the predicted exponent 3, so only a downward failure is possible. The two-point formula supplies at most one factor of 11: ν₁₁((15−k)!)+ν₁₁((2k+1)!)-ν₁₁(k!)≤1 for every 0≤k≤15. Attaining 11³ therefore requires more markings.",
    "compute": "Enumerate all 53,174 partitions λ of 42 and compute Iλ=⟨∏ᵢτ_(λᵢ+1)⟩₁₅ by shared-cache exact DVV recursion. This is exhaustive because Σ(aᵢ−1)=42. Accumulate G=gcd(T₃₀,{T₃₀Iλ}); all inputs are integers and D₁₅=T₃₀/G.",
    "progress_signal": "A completed gcd divisible by 11 certifies a downward counterexample. Conversely, a single tuple with 11∤T₃₀Iλ certifies equality at this pair and permits an early stop."
  }
]
