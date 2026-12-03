{
  "action": "deepen",
  "reason": "Search Schur shapes within four boxes of a column. This reaches many nonrow partitions beyond size 11 without computing their full Schur expansions. The column coefficient itself is a product; the neighboring coefficients involve exact subtractions where positivity could first fail.",
  "hypothesis": {
    "idea": "Test λ with b=|λ|−ℓ(λ) in {1,2,3,4}, prioritizing μ with many removable corners. These give several competing terms even when b is small.",
    "why": "Let L=ℓ(λ), let η be λ with its first column removed, and put D_m=[(-z)^m]J_μ[X−z] in plethystic notation. Then D_m=e_m^⊥J_μ. The transposed Bernstein creation formula gives [s_λ]J_μ=Σ_{i=0}^b(−1)^i⟨D_{L+i},h_i^⊥s_η⟩ in the Hall inner product. Every pairing has degree at most four.",
    "compute": "Compute D_m by summing (c_μ/c_ν)P_{μ/ν}[X]∏_{v∈ν}(q^{coarm(v)}−t^{coleg(v)+1}) over ν⊆μ of size m, where c is the hook product (1.1). The product follows from Macdonald principal specialization at (1−t⁻¹)/(1−t)=−t⁻¹ plethystically; the skew factor removes at most four boxes. Cross-check the extraction against the known n≤10 values, then search from n=12 upward, including zero-diagonal cases. Cancel before setting t=q^(−d). Certify a hit only by reporting μ, λ, d, a degree, and its exact negative coefficient after division by (q−1)^|μ|."
  }
}
