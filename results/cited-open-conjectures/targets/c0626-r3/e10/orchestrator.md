{
  "action": "deepen",
  "reason": "Test C₂⊕C₁₀² at k=2. Here D=T=20, so a 39-term sequence missing 20 suffices. The exact rank-two value s₁₀(C₅²)=18 forces any miss into a single binary parity profile, making an unrestricted search plausible.",
  "hypothesis": {
    "idea": "Search for a zero-total 40-term sequence in C₂³⊕C₅² missing 20. This is equivalent to the 39-term target: append the negative total in one direction and delete any term in the other, by complementation.",
    "why": "Pair within the eight binary fibres. Unless all eight multiplicities are odd, there are at most four odd fibres: their labels sum to zero, ruling out six since the two omitted labels are distinct. Hence there would be at least 18 pairs, ten of whose sums vanish in C₅². The only surviving profile leaves 16 pairs and one singleton in each fibre.",
    "compute": "Enumerate 16-term pair-sum multisets P in C₅² up to affine symmetry, pruning any prefix with a zero 10-sum. Compute H=C₅² minus the set of indexed eight-term sums of P; discard empty H. Singleton tags have fixed total −sum(P). For each of the seven complementary affine-plane pairs in C₂³, choose the negative tag sum of one plane from H. These seven choices and the total recover all eight tags uniquely by Walsh inversion over F₅; complementation handles the opposite planes. Then assign fibres and endpoints to the pairs, rejecting a split as soon as swapping a singleton with either endpoint produces a 20-sum. For any survivor, delete one term and report the explicit 39 terms and exact indexed DP count F(20,0)."
  }
}
