{
  "action": "deepen",
  "reason": "At (14,3), the 32-vertex candidate is only two red edges below the rank bound. This gives an exact deficit budget of four for searching all vertex orders, rather than just block orders.",
  "hypothesis": {
    "idea": "Some interleaving of four copies of each label in Z/8 has longest red traversal at most 13, with an edge blue exactly when its labels differ by 1, 4, or 7 modulo 8.",
    "why": "Let c(t)=min(t,13). There are 304 red edges against a maximum of 306. Telescoping the logged rank recurrences gives the exact identity Σ_j(c(j+1)−L[0,j]) + Σ_i(c(32−i)−R[i,31]) + Σ_{ij red, i<j} max(0,|L[i+1,j]−R[i,j−1]|−1) = 2(306−304) = 4. Every term is nonnegative in an avoiding order. Thus even partial prefixes and suffixes can exhaust the budget and rule out all their completions.",
    "compute": "Search the eight-label words with multiplicity four by exact SAT/CP or two-ended backtracking. Fix the first label to 0 by translation. Prune when any known rank exceeds 13 or the sum of distinct determined deficit terms exceeds four. For a survivor, print the word, independently recompute the maximum rank in both orientations, and count blue triangles on all 4,960 triples. Zero triangles and both maxima at most 13 certify R_ref≥33, versus the conjectured 32. If UNSAT, report only that this family is excluded."
  }
}
