{
  "action": "extremes",
  "reason": "Reverse the proposed order of the drops. When the positive minor terms come first, an explicit inner partition deletes all of them without changing any later negative term. This targets cancellation directly rather than searching for small coefficients.",
  "hypothesis": {
    "idea": "Take an outer partition with a successive drops of 3 followed by b drops of 1, where b>a≥1 and the last part is q≥1. Set k=2a and μ=(λ₂,…,λ_{k+1}). This connected family is a candidate for a negative linear coefficient.",
    "why": "Writing y_j=λ_{j+1}, the sign factor p−y_j−2j equals j for j≤a and 2a−j thereafter. With μ_i=y_i for i≤k, the first k fixed rows of the minor matrix form an identity block and vanish to its right. Thus C_j=0 for j≤k. For j>k the prefix factors out with determinant one, just as for the empty inner partition, so the negative terms survive unchanged.",
    "compute": "Compute the exact ratio R of the absolute surviving negative sum to the positive base 1/(r binom(p,r)); R>1 is the failure threshold. Sweep a, b−a, and q independently, then test other drop sequences whose sign factor crosses once from positive to negative, cutting at the last nonnegative index. For any R>1, report λ, μ and independently compute the strict-chain counts c_j to certify Σ_j (−1)^{j−1}c_j/j<0."
  }
}
