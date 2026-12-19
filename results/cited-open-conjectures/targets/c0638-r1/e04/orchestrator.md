{
  "action": "deepen",
  "reason": "The evidence favors Chen’s conjecture. The large-n edge tests checked k=2√n, but positivity there does not determine the sign even one fluctuation scale to either side.",
  "hypothesis": {
    "idea": "For n=m⁶ and k=2m³+sm, the gap remains positive at nonzero signed offsets s.",
    "why": "Here m=n^(1/6), so varying s probes distinct parts of the LIS distribution while staying outside Lemma 3.8’s tail regime.",
    "compute": "Take m=4,8,16,32,64,96 and s=±1,±2,±4,±6. Use certified rational bounds on the four fixed-n cumulative probabilities at k−2 through k+1. Difference them to enclose the three masses and bound p(n,k)²−p(n,k−1)p(n,k+1). Refine any interval containing zero; only a strictly negative upper bound certifies failure. Report the explicit (n,k) and exact rational certificate if one occurs."
  }
}
