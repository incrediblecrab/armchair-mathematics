{
  "action": "deepen",
  "reason": "The exact searches found plateaus but no decreases. Checking the cited theorem can settle infinitely many untested ranks at once; a wider scan cannot.",
  "hypothesis": {
    "idea": "Zanello’s theorem covers every admissible rectangle for a=2,3 and proves unimodality of the difference itself, not just coefficientwise nonnegativity.",
    "why": "By symmetry we may order the parameters as a≤b≤c≤d. The case a=b gives zero, so the key coverage question is whether the theorem includes every a<b≤c with a dividing bc, including b=c.",
    "compute": "Locate the theorem and map its parameters, divisibility conditions, and conclusion to the quoted statement. If it gives a decomposition, check that the summands are nonnegative and unimodal with common center bc/2. If a family is excluded, test that family using the exact Gaussian recurrence; certify any drop by reporting (a,b,c,d,k) and the adjacent coefficients D_{k−1}>D_k with k≤floor(bc/2)."
  }
}
