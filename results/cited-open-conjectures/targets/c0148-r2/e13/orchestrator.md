{
  "action": "extremes",
  "reason": "The evidence favors positivity. The 84 versus 85 discrepancy rules out the graph formula, not Wilson’s conjecture. Width four is the first place to test three stacked exceptional pairs, and the number of such stacks can be maximized explicitly.",
  "hypothesis": {
    "idea": "At h=1, test packed sources ρ=(4^a,3^b,2^c,1) with a≥3 and b,c≥2. The smallest is (4³,3²,2²,1), of size 23.",
    "why": "In column j of ρ′, for 1≤j≤a−2, the three upper cells have arm−leg values a−j, a+b−j−1, and a+b+c−j−2. All three are exceptional and distinct. Taking b=c=2 maximizes the number of these columns under a size bound; varying b and c independently tests unequal gaps.",
    "compute": "Use the exact Schur recurrence on every source in this family of size ≤36, then extend the maximal-stack line b=c=2 through a=12. Check every dominated target and every degree through ⌊D/2⌋ by reciprocity. Verify any negative entry independently from (1.1), specializing only after cancellation, and report ρ, h, λ, d and the signed integer."
  }
}
