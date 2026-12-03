{
  "action": "extremes",
  "reason": "Even an L¹ bound on the signed edge sum G fails for quadratics. Take k disjoint blocks of even size m, write S_j for their sign sums, and multilinearize h = ∑ⱼ S_j². On the event that no S_j vanishes, G = ∑ⱼ |S_j|. This event contributes k E|S₁| Pr(S₁ ≠ 0)^(k−1) to E|G|. For k ≍ √m that is Θ(m), whereas √n ≍ m^(3/4). The key question is how much of this excess a single polynomial threshold can detect.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Test whether every weighted sum of disjoint block squares h = ∑ⱼ a_j S_j² has I(sgn(h−t)) = O(√n), uniformly in the block sizes, signed weights, and threshold.",
    "why": "Both the number and size of blocks can grow. This family separates cancellation caused by the threshold from any estimate on |G| alone, and allows a direct test of whether contributions from different scales accumulate.",
    "compute": "For a coordinate in block j, let R be the sum of the other signs in that block and U the score outside it. The two endpoint scores are A = U + a_j(R−1)² and B = U + a_j(R+1)². Its exact influence is Pr(min(A,B) < t ≤ max(A,B)). Use binomial counts and convolution to maximize the sum over t, first at k ≍ √m and then with unequal scales. Seek a concentration bound on these interval probabilities that remains summable over blocks; a negative answer to P requires an unbounded ratio, not a finite excess."
  }
}
