{
  "action": "deepen",
  "reason": "Defect 5 is the first unresolved case and the last with quadratic gamma polynomial. The defect-4 suffix certificate gives an exact method to try, without assuming one separator works for every profile.",
  "hypothesis": {
    "idea": "Every defect-5 row satisfies L(c)=c g₁−c²g₀−g₂≥0 for some positive rational c determined by parity and a bounded suffix.",
    "why": "The identity disc(G)=(g₁−2c g₀)²+4g₀L(c) makes a nonnegative pullback sufficient. Different suffixes can use different c without weakening the conclusion.",
    "compute": "At K=5+s, pull back the weights (−c²,c,−1), keeping c symbolic. Intersect the exact inequalities in c from the parity-grid forward differences; close a suffix when a rational c satisfies them all. Branch only on unresolved suffixes and evaluate empty prefixes directly. A failed separator is not a counterexample: report one only for an explicit profile and i whose reconstructed row has fewer distinct real zeros than its squarefree degree by an exact Sturm count."
  }
}
