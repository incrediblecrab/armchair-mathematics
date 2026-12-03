{
  "action": "deepen",
  "reason": "The open width-four family's lower edge and bulk are positive, but neither controls every finite-k coefficient. Its exact calculation is smaller than the 12-state bound suggests: only eight dominance states survive for s≥2.",
  "hypothesis": {
    "idea": "Prove positivity for the reduced transition (4,2^m) → (3,2^{m−1},1³) for every m≥2 and k≥1. Taking m=2s and restoring s−1 common fours would settle the open family.",
    "why": "The dual interval consists of partitions e=(m+3−x,m+x−y,1+y−z,z). For y=0 only x∈{0,1}, z=0 survive; for y=1 there are six choices x∈{0,1,2}, z∈{0,1}. All eight are valid for m≥3; m=2 omits one. Since e₃+e₄≤2, each monomial coefficient needs at most two boxes removed by horizontal-strip branching before reaching two variables.",
    "compute": "Compute the eight-state triangular inversion symbolically in t, t^m and t^k, handling m=2 separately. Multiply the bottom entry by the reduced hook product [3k+m+1][2k+m+1][k+1]∏_{j=1}^m[k+j][j], cancel exactly, and seek a sum of manifestly nonnegative terms. If a negative coefficient appears, report the reduced partitions, m,k,d and the exact coefficient verified independently by Pieri; a negative intermediate term does not count."
  }
}
