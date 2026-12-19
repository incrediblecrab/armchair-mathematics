{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Before extending the F₄ table past 36, test a different possible obstruction: F₃ is excluded, but its quadratic and cubic extensions are admissible, and neither contains the other.",
  "hypothesis": {
    "idea": "A half-length missing over F₃ might remain missing over F₉ or F₂₇. Only half-lengths missing over F₃ need testing: every F₃ witness survives in both extensions.",
    "why": "The exact F₃ screen is cheap: with cₙ=1 there are only 2^(n−1) words. It selects candidate half-lengths by a necessary condition for failure rather than by another failed symmetry search.",
    "compute": "Enumerate normalized F₃ weights for 3≤n≤20. At each zero count, test F₉ and F₂₇ independently, smallest n first, skipping known positive cases. For an exact search fix c₁,…,cₙ₋₃ and leave x=cₙ₋₂ and y=cₙ₋₁ unknown. Their edges are adjacent, so no matching contains both: Q−zⁿ=A+xB+yC. Solve all coefficient equations simultaneously, retaining every solution with xy≠0, including rank-deficient cases. Verify hits directly by (1). Claim a counterexample at k=2n−4 only with a reproducible zero count over every prefix in the admissible field."
  }
}
