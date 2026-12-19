{
  "action": "deepen",
  "reason": "The evidence favors the statement. The proposed proof now turns on a specific use of Lemma 16 and a reproducible integer screen; auditing those is more decisive than searching larger graphs.",
  "hypothesis": {
    "idea": "The bridge replacement is valid for every rooted component, and the finite screen leaves only the four reported triples, none of which permits R < rad.",
    "why": "The lemma need not be checked on arbitrary bridge replacements. For a component A rooted at x, put h = ecc_A(x), attach a path of length L > max(2, diam(A)), and let W be the contribution of the original edges of A using the capped degrees. The cap has diameter L+h. After canceling the added path terms, the required bound is exactly W + 1/√(2d_x) ≥ h/2 + 1/√2, where d_x = deg_A(x)+1.",
    "compute": "Check Lemma 16 against its original statement, including hypotheses and exceptions, and derive the displayed rooted inequality. Independently rederive the bound n < 512 and replay the screen in integer arithmetic, rejecting a triple only if there exists one k that works for every j. Compare the survivors with (9,3,4), (11,3,5), (12,4,5), (13,3,6), then verify S ≤ n−2r in each. A failed proof step is a gap, not a counterexample."
  }
}
