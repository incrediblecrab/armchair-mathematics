{
  "action": "deepen",
  "reason": "Target ranks five and six with a flag inequality that would settle both ranks for every matroid. If it fails, the violating matroid gives a concrete starting point for a counterexample search.",
  "hypothesis": {
    "idea": "Write m(F,G)=|μ(F,G)| and N=m(0,1). Let A_i be the sum of m(0,F)m(F,1) over rank-i flats, and A_ij the sum of m(0,F)m(F,G)m(G,1) over chains of ranks i,j. Test whether N A_ij ≤ A_i A_j for nonconsecutive i<j in [r−2].",
    "why": "Splitting falling chains at i and j gives u_i=A_i−N and v_ij=A_ij−A_i−A_j+N, the flag-h counts with exactly those ascents. The proposed inequality is exactly N v_ij ≤ u_i u_j. In rank six the eligible pairs are 13, 14, 24, so Nγ₂ ≤ (u₁+u₂)(u₃+u₄) ≤ γ₁²/4. In rank five only 13 occurs, giving the same bound. Since N=γ₀, this proves the required quadratic discriminant is nonnegative.",
    "compute": "Compute the pairwise slacks from integer Möbius tables for small rank-five and rank-six matroids and asymmetric extensions of dense flats. Seek a falling-chain injection proving nonnegative slack. If a slack is negative, test the full discriminant before pursuing that family: a failed pairwise bound is not a counterexample. Certify any negative discriminant by rebuilding H* from QH*=Z for the explicit matroid."
  }
}
