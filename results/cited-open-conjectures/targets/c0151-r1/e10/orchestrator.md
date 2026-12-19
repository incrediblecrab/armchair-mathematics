{
  "action": "deepen",
  "reason": "The evidence favors (3), but the strongest unresolved claim is that it holds for every graph with clique number 3. An exact audit would settle that entire case and, by the 1+3 partition argument, exclude every clique-number-4 graph with an independent set meeting all its 4-cliques.",
  "hypothesis": {
    "idea": "Use the reported polynomial f to certify tr f(3A/n) ≤ 4 for every K₄-free graph. Drop the π₁ improvement: the weaker bound already implies (3).",
    "why": "The scalar majorant gives 9s⁺/n² ≤ tr f(3A/n), with equality on balanced complete tripartite graphs. That equality also gives exact nullspace constraints for the flag Gram matrices, reducing the rational certificate search.",
    "compute": "Expand each trace moment as a cycle density, treating the length-two cycle as one edge. Enumerate the K₄-free eight-slot graphs and solve for rational flag Gram matrices after imposing the nullspace constraints from the balanced tripartite graph. Use distinct slots when evaluating coefficients on an eight-slot graph, but sample those eight vertices independently with replacement in G. Return the ordered flag bases, rational matrices, exact PSD checks, and an exhaustive rational check that every residual is nonnegative. A failed certificate is not a counterexample."
  }
}
