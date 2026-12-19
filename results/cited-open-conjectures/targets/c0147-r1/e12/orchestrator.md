{
  "action": "deepen",
  "reason": "The evidence favors positivity. Size 11 is the first unexcluded size, and a sharper bound makes an exhaustive all-k test possible with the same two primes.",
  "hypothesis": {
    "idea": "Every normalized Schur coefficient is nonnegative for all 56 source partitions of size 11 and every positive k.",
    "why": "In alternant extraction, a permutation π contributes only if λ_i−i+π(i)≥0 for every i. Assign π(i) from the last row upward. The allowed sets are nested, leaving exactly min(i,λ_i+1) choices at row i. Their product is at most 2^(n−1): row 1 has one choice and λ_i+1≤2^λ_i elsewhere. With the existing monomial bound, twice the absolute value of any numerator entry is therefore at most 4^n n!, which at n=11 is below 998244353·469762049. Signed reconstruction is unique.",
    "compute": "Recover every bivariate numerator at K=56. Check actual coefficients for 1≤k≤A and certify k>A using the fixed- and variable-remainder forward differences through total order 10. If a difference is negative, test actual coefficients in that region; it is not itself a witness. Independently recompute any negative [q^d s_λ] from (2.1) and (1.1), recording μ, λ, k, d and its exact value."
  }
}
