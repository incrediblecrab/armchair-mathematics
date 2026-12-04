{
  "action": "synth",
  "reason": "Combine the binomial edge count with the common Fourier witness for disjoint squares. Target thresholds of sums of arbitrary degree-d polynomials in independent block sums, with no restriction on block sizes or coefficients. This avoids Gaussian replacement entirely for this subclass.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For one m-bit block with score q(S), let H(t) be the block influence at threshold t and σ the standard deviation of q(S). Prove Var_total(H) ≤ 2d√m and ∫ H(t) dt ≤ 2√(dm)σ. Consequently, on a partition of the threshold line into intervals of length σ, the sum of the interval suprema of H is at most (2d+2√d)√m.",
    "why": "The consecutive differences q(s+2)−q(s) have at most d monotonicity runs of q on the grid. Within each run the crossing intervals tile one score interval, and their heights are a subsequence of the unimodal deleted-bit masses multiplied by m. This bounds total variation even at threshold atoms. The integral instead counts absolute edge increments and is bounded by the degree-d Fourier energy inequality.",
    "compute": "Discard constant blocks. Bound each expected block influence by its sum of interval suprema times the concentration of the other scores on an interval of length σ. For independent copies V,V′ of a block score, hypercontractivity and Paley–Zygmund give Pr(|V−V′|≥σ) ≥ 1/(4·9^d). Use this in the common-witness argument and Bessel’s inequality to obtain O(9^d d√n). Then test a scale-by-scale charge against the actual distribution of |V−V′| rather than its single σ-tail; removing the exponential loss is the step needed for a uniform O(d√n) bound on this subclass."
  }
}
