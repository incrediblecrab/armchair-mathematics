{
  "action": "deepen",
  "reason": "Every row through n=400 is certified at all orders. The near-doubling of the certification thresholds points to a specific untested regime: n near 680 and k near 0.586n, well to the right of the Tracy–Widom shoulder.",
  "hypothesis": {
    "idea": "The last index to attain the factor-3 bound lies near k=(2−√2)n, and the transition from order 7 to 8 near n=680 is a delay in certification, not a negative iterate.",
    "why": "The long-first-row approximation A_k=binom(n,k)^2(n−k)! has log-curvature log(A_k²/(A_{k−1}A_{k+1})) asymptotic to 2/k+1/(n−k) for k proportional to n. Its minimum is approximately (3+2√2)/n at k=(2−√2)n. If each iterate roughly doubles that curvature, order 7 reaches the factor-3 threshold near n=128(3+2√2)/log(3)≈679. This predicts where to look, not the sign.",
    "compute": "Reconstruct complete exact rows for 401≤n≤700, prioritizing 670≤n≤690. Iterate with zero padding until a negative entry or a row-wide factor-3 certificate appears; record the minimizing index at the preceding order. For any negative, independently reconstruct its initial coefficient window and report (n,k,r) and the exact preceding triple (u,v,w) with v²<uw."
  }
}
