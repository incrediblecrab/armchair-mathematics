{
  "action": "deepen",
  "reason": "The last witness failed on a graph already settled by 4-colorability. Instead of fitting another witness there, search directly for spectral violations among graphs that evade both proved partition bounds. These restrictions exclude no clique-four counterexample.",
  "hypothesis": {
    "idea": "Search weighted K₅-free templates that admit neither a 2+2 nor a 1+3 budget partition, enforcing both obstructions during the spectral edge search rather than filtering afterward.",
    "why": "For every red/blue coloring, a surviving template must contain a monochromatic triangle, and it must contain either a red edge or a blue K₄. Each failed condition gives a constraint valid for every possible counterexample, not just for the current template. Both obstructions persist under positive independent blow-ups.",
    "compute": "Fix a K₄ and positive bag proportions p. For a PSD matrix X of Frobenius norm one, maximize ⟨X,diag(√p) A diag(√p)⟩ over K₅-free edge masks. Whenever a partition exists, add the corresponding clique-disjunction constraint for that coloring and reoptimize. Alternate edge, weight, and spectral-witness updates on surviving templates. A score above 3/4 is the target; certify it with integer bag sizes and rational isolating intervals for the positive eigenvalues of A diag(w) whose squared lower endpoints, counted with multiplicity, sum to more than 9(Σw)²/16."
  }
}
