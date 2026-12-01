{
  "faithful": true,
  "refutes_paper": true,
  "known": false,
  "plausible_witness": true,
  "verdict": "genuine",
  "paper_statement": "§5, Discussion on the Threshold (unnumbered): “We think that it may be possible to find a better encoding of the deck such that H(D) = o(nᵈ) even when kᵈ ≥ (1+ϵ) log nᵈ/H(π), which would prove non-identifiability of the lattice for a higher value (and disqualify kᵈ = log nᵈ/H(π) as a possibility for the true threshold).”",
  "reason": "The witness rules out the proposed encoding, not non-identifiability itself: d = 2 is admissible, and π = (1/3, 2/3) is positive and non-uniform with h = H(π) = log 3 − (2/3) log 2 > 0. The ordered tuple X of m = ⌊n/k⌋² disjoint cards has entropy mk²h by independence. Since “the k-deck contains (n − k + 1)ᵈ total cards” (§1), each entry of X has at most n² possible values given D, so H(X|D) ≤ m log(n²). The assumed k²h ≥ (1+ϵ) log(n²) therefore gives H(D) ≥ H(X) − H(X|D) ≥ mk²hϵ/(1+ϵ) ≥ n²hϵ/[4(1+ϵ)], using k⌊n/k⌋ ≥ n/2 for every 1 ≤ k ≤ n. This rules out convergence to zero for every fixed ϵ > 0; the same calculation in dimension d replaces 4 by 2ᵈ. The proof of Lemma 3.9 does say “Partition the lattice into non-overlapping regions of kᵈ vertices”, but it does not record this lower bound, and §5 says “However, we do not rule out this possibility.”",
  "check_next": "Verify the conditional count: for each realized deck, the ordered tuple has at most ((n−k+1)²)ᵐ possibilities because every selected card occurs in the deck, not because its position can be recovered."
}
