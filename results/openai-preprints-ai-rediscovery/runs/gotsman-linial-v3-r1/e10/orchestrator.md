{
  "action": "deepen",
  "reason": "Target an unbounded number of quadratic spikes on disjoint blocks, with arbitrary block sizes and signed weights. This avoids another fixed-r induction. The key is to charge every block’s concentration cost to a Fourier coefficient of the same Boolean function, so the costs are square-summable even when the scales differ.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Write V_j = λ_j S_j² for the weighted squared sign sum on block j of size m_j, and s_j = |λ_j|m_j. Discard constant blocks. Prove I_j ≤ C√m_j Q_j, where Q_j is the maximal mass of Σ_{k≠j} V_k in an interval of radius s_j/16. Then prove Σ_j Q_j² ≤ C independently of the weights; Cauchy–Schwarz gives I ≤ C√n.",
    "why": "Let Y_k be V_k−V'_k with probability 1/2 and zero otherwise, independently. Its characteristic function is (1+|φ_k|²)/2 ≥ |φ_k|. The triangular kernel of radius s_j/8 has nonnegative Fourier transform and is at least 1/2 on the interval of radius s_j/16. Fourier inversion therefore gives Q_j ≤ 2 Pr(|Σ_{k≠j}Y_k| < s_j/8), uniformly over interval centers. The verified energy clusters give Pr(|Y_j| ≥ s_j/4) ≥ c > 0. For independent fair signs ε_k, set F = sgn(Σ_k ε_k|Y_k|). Conditioning on the magnitudes and all other signs yields E[ε_j F] ≥ c Q_j/2: on the strict central event the jth sign decides F, and elsewhere its contribution is nonnegative. Bessel’s inequality now bounds all Q_j at once.",
    "compute": "Close the block-flux estimate first. Conditional on the other blocks, a flip crosses at one of at most two boundary layers of S_j. Bin the effective threshold in intervals of width s_j/8; in the hth bin on the active side, the binomial point-mass bound should give conditional flux ≤ C√m_j exp(−c h). Sum against Q_j, checking ties, negative λ_j and m_j=2. Isolate the triangular-kernel comparison as a reusable lemma for arbitrary independent block scores."
  }
}
