{
  "action": "deepen",
  "reason": "Rank seven is the first rank where the paving result leaves a cubic gamma polynomial unresolved. Hyperplane sizes determine every eligible flag count for paving matroids, so this family can be searched in high rank without enumerating lattices.",
  "hypothesis": {
    "idea": "At fixed rank r and ground-set size n, the gamma polynomials of the single-hyperplane-size profiles have a common interlacer. If so, every rank-r paving matroid on n elements satisfies the conjecture.",
    "why": "Every (r−1)-subset lies in exactly one hyperplane. If h_k counts size-k hyperplanes, the flag counts are affine in the histogram, so the gamma polynomial is a convex combination of single-size profiles with weights h_k binom(k,r−1)/binom(n,r−1). These profiles need not themselves be realizable.",
    "compute": "For r−1 ≤ k < n, the single-size profile has N_k = binom(n−1,r−2)(n−k)/k and A_j/N_k = binom(r−2,j) n k/((n−j)(k−j)) for 1 ≤ j ≤ r−2. For a nonempty cut set T ending at j, multiply A_j by the multinomial of the successive rank gaps from 0 to j, since the lower interval is Boolean. Recover gamma by inclusion–exclusion and test common interlacing by exact root isolation, starting at r=7. If interlacing fails, locate a bad mixture and search for an explicit block packing of that profile: large hyperplanes must meet in at most r−2 points, and uncovered (r−1)-sets become hyperplanes. Count only a realized matroid whose independently rebuilt QH*=Z polynomial fails an exact Sturm count."
  }
}
