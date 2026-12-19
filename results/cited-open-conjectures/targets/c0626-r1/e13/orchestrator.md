{
  "action": "deepen",
  "reason": "Revisit exponent two with an exact reduction: any binary failure at target length M can be padded with new independent basis elements to give a failure in G=C₂^(M−1). Thus one matrix search per even M covers every eligible binary rank, without a support or symmetry assumption.",
  "hypothesis": {
    "idea": "Seek an M×M binary matrix A with odd row and column sums such that wt(x)+wt(xA)≠M for every binary row vector x.",
    "why": "At the boundary D=M, the required sequence length is 2M−1. Translate its terms to make their total zero; this preserves every even-length zero sum. The binary kernel then contains the all-ones word, so weight M is absent exactly when both M and M−1 are absent. Extend an M-dimensional subcode containing that word by a parity bit. In systematic form [I|A], evenness gives odd row sums and the all-ones word gives odd column sums. Conversely, puncturing such a code yields the required sequence as the columns of a parity-check matrix.",
    "compute": "Try the first unexcluded M among 6, 10, 12, 14 and 18. Use incremental XOR/cardinality SAT: for each proposed A, enumerate x with first bit zero, and add the violated weight constraint for each balanced word found. Complements cover the other half. Do not require A to be invertible. For a surviving A, output the punctured parity-check columns and the exact indexed certificate N_M = (1/2)·#{x : wt(x)+wt(xA)=M} = 0, with k=M/2. Treat a timeout as unresolved, not as exclusion."
  }
}
