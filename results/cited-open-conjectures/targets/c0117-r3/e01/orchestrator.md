{
  "action": "team",
  "reason": "Start with an exact census, then extend it in both tails, where fixed degree or fixed distance from the leading term makes much larger sizes accessible.",
  "hypothesis": {
    "idea": "Test three possible locations for a negative coefficient: the interior at modest sizes, fixed low degree at large sizes, and fixed distance below the leading degree at large sizes.",
    "why": "The strong condition requires every pair m≤n, so checking only m=n could miss a failure. The two tails can be computed without enumerating all partitions of a large integer.",
    "compute": "1. Compute P_{r,k}=sum_{λ⊢r, λ₁=k}(f^λ)² by Robinson–Schensted and the hook-length formula for r≤50, with P₀=1. Scan every coefficient for 1≤m≤n≤49. 2. Use Gessel's Bessel determinant for the cumulative counts with LIS≤k, then difference in k; test degrees d≤8 for all 1≤m≤n≤200. 3. For deficits j≤10, compute P_{r,r−j} using only shapes (r−j,μ) with μ⊢j and μ₁≤r−j; test degrees m+n−j for all 1≤m≤n≤500. For any negative result, report (m,n,d) and both exact product coefficients, not just their difference."
  }
}
