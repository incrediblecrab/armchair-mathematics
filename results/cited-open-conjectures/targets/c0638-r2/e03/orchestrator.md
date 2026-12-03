{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. The proportional ray closest to equality is already covered by Lemma 3.8, but the shoulder tests leave gaps between their last tested center and the lemma’s cutoff. A contiguous sweep tests those gaps without assuming where the ratio is smallest.",
  "hypothesis": {
    "idea": "A finite-size failure could occur beyond k=⌊2√n⌋+9 but below the first center covered by Lemma 3.8.",
    "why": "The exact ratio decreased through the tested shoulder at every reported size. That does not predict a sign change, but it makes the untested continuation more informative than another sample on a covered ray.",
    "compute": "For each n, set K=min(n−1,max(64,⌈√(15n)⌉)); every interior k>K meets both lemma conditions. Reuse the F_j coefficients and extend through F_{K+1} as needed to test every untested center 2≤k≤K, first through n=256 and then through n=512. Reconstruct each mass (n!)²[zⁿ](F_j−F_{j−1}) with CRT modulus greater than n! before comparing products. If D<0, independently recompute the three masses by the RSK hook-length sum and report (n,k), the triple, and the exact signed D. Otherwise report the completed range and its minimum interior ratio by exact cross-multiplication."
  }
}
