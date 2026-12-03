{
  "action": "deepen",
  "reason": "A winning cluster must contain two consecutive hits with a small index gap. Factoring the difference of their squares finds every possible residue for such a cluster without scanning all residues modulo each step.",
  "hypothesis": {
    "idea": "Test exhaustively whether any primitive step 8192 < q ≤ 262144 admits a winning cluster, using a close pair of squares as its anchor.",
    "why": "If k hits have index span < H(k), one of their k−1 gaps is at most floor((H(k)−1)/(k−1)). Also, when k>R, the root span is at least q·floor((k−1)/R) ≥ qk/(2R), so the index span is at least qk²/(4R²). Thus whenever q ≥ 3R²/2, no k>R can win, since H(k)<3k²/8.",
    "compute": "For each q use K=R if 2q≥3R², otherwise K=10R−1 from the prior cutoff. Skip K<5. For each j from 1 through max_{5≤k≤K} floor((H(k)−1)/(k−1)), enumerate factor pairs de=qj with d<e of equal parity. Then x=(e−d)/2 and y=(e+d)/2 satisfy y²−x²=qj. Retain the distinct residues x² mod q with gcd(x,q)=1. For each, generate its sorted roots by CRT and test every first-period start and 5≤k≤K, including period crossings. For a strict win return N=H(k), q, a equal to the starting root squared, and all k hit indices; otherwise report the exact step range excluded."
  }
}
