{
  "action": "deepen",
  "reason": "The evidence favors positivity. A saturated dominance cut may reduce a Schur coefficient to two smaller ones times positive hook factors. This would distinguish genuinely new tests from large examples already implied by smaller cases.",
  "hypothesis": {
    "idea": "Let ν be a sorted representative and λ dominated by ν. Suppose their first r parts have the same sum, with r≤ℓ(ν). Set b=ν_r, let α and σ be the first r parts of ν and λ respectively with b subtracted from each, and let β and τ be their remaining tails. Then C_d(ν,λ)=C_d(α,σ)C_d(β,τ) times the product of q^(−h)[h] over the first b columns of the first r rows of ν, where h=d(leg+1)−arm is computed in ν.",
    "why": "At generic q,t, scale the first r variables by z. In the highest z-degree, the Macdonald difference operator separates into the operators on the two variable sets; its eigenvalue and monicity should identify the leading term of P_ν as P_top(X)P_β(Y). Schur functions split the same way at that degree. In r variables the common b-column rectangle is a determinant power and can be removed from both top indices. Every remaining cell retains its hooks, and every removed cell has h>0 by the representative row-gap bound.",
    "compute": "Prove the leading-term identity before specialization and check the factorization against existing exact coordinates. Then search only pairs with ℓ(λ)>ℓ(ν) and every proper dominance prefix strict. Their distance N(λ)−N(ν) is at least ℓ(λ)−1, so the distance-five search necessarily missed all such pairs of Schur length seven or more. Prioritize those pairs at n=23–30, width≥5, d=1–4 using the nonvanishing specialized pivot. Verify any negative Laurent coefficient independently from generic J before reporting it."
  }
}
