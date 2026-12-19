{
  "action": "deepen",
  "reason": "Test both binary labels simultaneously in C₂²⊕C₄³. The previous search required one bit to avoid every projected 12-sum on the 21-term prefix; a counterexample need not admit such a bit. A quadratic consistency test can rule out all labelings of a projection at once.",
  "hypothesis": {
    "idea": "Some length-23 projection Pxy formed from one of the 736 prefixes P and two terms x,y∈C₄³ may admit an avoiding two-bit lift, even though no lift tested so far works.",
    "why": "For each incidence vector w of an indexed projected 12-term zero sum, labels h,j avoid a lifted zero sum exactly when (w·h)+(w·j)+(w·h)(w·j)=1 over F₂. Thus a necessary condition is a single zero-constant quadratic q with q(w)=1 on every such row. Inconsistency rules out the entire projection without assuming equal labels on repeated terms.",
    "compute": "For each P and all 2,080 unordered pairs x,y, solve q(w)=1 by binary elimination on the linear and squarefree quadratic monomials. Reuse the prefix rows and bucket the 11- and 10-subsets by sum for rows using appended terms. For each consistent system, solve the original two-bit constraints exactly; quadratic consistency alone is not a witness. For any solution, output the 23 labeled terms and independently compute the indexed count N₁₂ by group-ring DP. N₁₂=0 is decisive since D=12, n=4 and k=3."
  }
}
