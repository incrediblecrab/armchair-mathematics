{
  "action": "deepen",
  "reason": "The evidence favors the conjecture, but the three-row and three-column searches both miss inputs with width and length at least four. Width four is the cheapest way to test this gap because the three-column results supply the base of an exact Pieri recurrence.",
  "hypothesis": {
    "idea": "Test every width-four input μ with at least four rows and 12≤|μ|≤22, prioritizing those with all four row lengths present.",
    "why": "Deleting the fourth column of height r gives a three-column shape ν. In e_r J_ν, only μ has fourth-column height r: all r added cells must go into that column. Every other output is therefore known or can be solved first.",
    "compute": "Solve in increasing fourth-column height over Q(q,t), dividing by the Pieri pivot before specializing. For 1≤d≤2|μ|, scan the full normalized Laurent coefficients for λ dominated by μ with |μ|−ℓ(λ)≥5 and ℓ(λ)≥m*. If a negative occurs, independently recompute it from Macdonald orthogonality and report μ, λ, k=−d, the exponent, and the exact coefficient."
  }
}
