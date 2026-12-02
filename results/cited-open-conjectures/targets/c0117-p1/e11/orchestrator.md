{
  "action": "deepen",
  "reason": "The insertion and moment bounds apply on opposite sides of a degree split at d=2m−2. Combining them could exclude every degree for n≥C m³ log(2m), without computing another full permutation row.",
  "hypothesis": {
    "idea": "For d≥2m−2 and n≥m³, every maximum-insertion contribution is nonnegative. For smaller d, the existing Haar bound gives an all-degree cutoff of order m³ log(2m) if its m! term is retained.",
    "why": "Set s=m−1. For 2≤i≤s, try proving p(s,i−1)≤s²p(s,i): delete a lower corner from each shape of width i−1, group by the resulting μ, and use Σ_{λ covering μ} f^λ=s f^μ before squaring. Adding a first-row cell to μ then gives distinct shapes of width i. This controls the insertion loss when few slots increase the LIS; when at least m slots increase it, the long-side LIS length ℓ=d−i≥m−1 supplies enough preserving slots for i≤s.",
    "compute": "Verify the shape bound and apply p(m,i)≤(m−1)p(s,i)+m p(s,i−1) separately for u<m and u≥m, handling i=m exactly. For d<2m−2 and k=d−1≥2, use n≥(8k/15)ln[J(1+w+m!)] from the raw moment estimate. Derive an explicit integer cutoff uniform in d, then use exact insertion endpoints and moment ratios to shrink it at m=11 and check any remaining open coefficients."
  }
}
