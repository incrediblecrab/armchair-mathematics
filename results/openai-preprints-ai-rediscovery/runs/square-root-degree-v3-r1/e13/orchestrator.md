{
  "action": "deepen",
  "reason": "Search read-once branching programs for a weighted counterexample. Unlike truth-table enumeration, this can test gates on many inputs while preserving Booleanity. The key is to search for terminal labels that cancel every expensive Fourier mask, rather than hoping a randomly chosen gate has low degree.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Use a small state space with two deterministic transition matrices per input and a terminal sign vector h. Look for transitions where the expensive Fourier masks span a proper subspace, but the singleton rows retain a large projection onto a sign vector orthogonal to that subspace.",
    "why": "For mask S, its Fourier coefficient is 2⁻ⁿ times the initial state row multiplied at each step by T₊−T₋ on S or T₊+T₋ off S, then by h. For fixed rational weights r, score a row by the sum of rᵢ² on its mask. At each step it suffices to retain a basis greedily in decreasing score: a discarded row is spanned by rows of at least its score, and applying either next matrix preserves that dependence. Thus the retained final rows of score ≥1 span *all* forbidden rows.",
    "compute": "Track the singleton rows separately. Search transition sequences modulo state relabeling, prioritizing those whose high-score span loses rank. Solve for h ∈ {−1,1}ʷ annihilating the final rows of score ≥1, and test whether the exact aligned gain Σᵢ rᵢ|f̂({i})| exceeds 1. Include unequal weights and state-merging transitions. A hit gives a compact rational witness to verify before formalizing delayed amplification."
  }
}
