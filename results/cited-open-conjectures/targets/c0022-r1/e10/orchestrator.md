{
  "action": "deepen",
  "reason": "For reflected diameter 12, only index 10 and even valencies 34 through 296 remain. A necessary integer-root test makes this a finite search without a catalogue assumption.",
  "hypothesis": {
    "idea": "Exclude the remaining bipartite antipodal double covers of diameter 12, or isolate a feasible array for realization.",
    "why": "On the antipode-antisymmetric subspace, the three distinct squared eigenvalues are roots of a monic integer cubic f. Their multiplicity-weighted mean is k: A² has diagonal k and vanishes between antipodes. If f were irreducible, the multiplicities would be equal, so its roots would sum to 3k. But the six-layer recurrence gives their sum as Σ_{j=1}^5 (k−c_{j−1})c_j ≥ 5k−4 > 3k, since 0=c₀<c₁=1≤⋯≤c₅≤k/2. Thus f must have an integer root.",
    "compute": "Enumerate c₂≤c₃≤c₄≤c₅≤k/2, completing each array by c₆=k/2 and reflection. Prune by layer integrality and discard f if it has no root modulo any tested prime. For survivors, isolate θ₁ as the positive square root of the largest root of f and test both D(10,11)>0 and D(10,12)>0 exactly. Check intersection numbers and multiplicities on winners; report a counterexample only with an explicit realization."
  }
}
