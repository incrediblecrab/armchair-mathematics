{
  "action": "extremes",
  "reason": "The apparent negatives in the degree-window search all canceled. A different target is the edge of Schur support: three dominance bounds can be nearly tight at once, leaving a small exact computation even for large shapes.",
  "hypothesis": {
    "idea": "Test k=2 with ν=μ′=(3h+1,3h,2h+1,2h,h+1,h,1), 1≤h≤6. Put γ=(6h+1,4h+1,2h+1,1). Test every four-part λ′ of size |ν| for which each of the first three prefix sums falls short of the corresponding γ prefix sum by 0, 1, or 2.",
    "why": "Macdonald duality gives [s_λ]J_μ(X;q,q²)=[s_{λ′}]J_ν[X(1+q);q²,q]. In the doubled alphabet, the first j variable pairs can occupy only the first 2j rows of ν, giving exactly the prefix bounds γ. Small deficits therefore prune the branching chains while retaining the alternating terms needed for Schur extraction.",
    "compute": "Branch in the ordered alphabet x₁,qx₁,…,x₄,qx₄. Use the four-variable Schur alternant to extract λ′, discarding a term if its required prefix weight exceeds the bound. Include the integral factor and divide exactly by (1−q)^|ν| before checking signs in every degree. For any negative, report h, μ, λ, k, d and independently recompute the coefficient from (1.1) and (2.1)."
  }
}
