{
  "action": "deepen",
  "reason": "Target κ = 1/32 with a shorter mollifier. For length T^(2/9), shift R = 2, and linear polynomials P(u) = u and Q(v) = 1 − v, the predicted mean-square constant is about 6.809, below exp(2(1 − 1/32)) ≈ 6.941. This leaves room for a simpler error estimate. The verified bound remains κ = 0.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove the off-diagonal estimate for the smoothed, shifted twisted second moment before attempting the full mollified estimate.",
    "why": "In the product approximate functional equation, truncate at mn ≤ T^(1+δ). For twist indices h,k ≤ T^(2/9) with hm and kn within a factor of two, hm ≠ kn gives |hm − kn| ≥ 1 and hence T|log(hm/kn)| ≳ T^(5/18−δ/2). Away from that factor-of-two range the phase derivative is even larger. Repeated integration by parts can therefore save a power after summation without cancellation from Möbius coefficients.",
    "compute": "Fix δ = 1/18, giving phase separation ≳ T^1/4. Formalize the separation and a repeated-integration-by-parts bound with explicit weight-derivative hypotheses, then verify those hypotheses for both approximate-functional-equation weights uniformly for complex shifts of modulus ≤ 3/log T. Keep hm = kn as a separate diagonal sum; neither its evaluation nor the positive density follows from the off-diagonal bound alone."
  }
}
