{
  "action": "deepen",
  "reason": "The proportional shoulder has the largest initial ratios, but a large ratio alone does not cause failure: variation between neighboring ratios matters. The Tracy–Widom scaling limit offers a way to search for that instability at depths beyond five without first computing enormous permutation rows.",
  "hypothesis": {
    "idea": "A higher iterate of the Tracy–Widom GUE density loses log-concavity at some scaled position s, identifying a candidate k near 2√n+s n^(1/6) for large n.",
    "why": "On a mesh of width h=n^(-1/6), the leading term of Lf is h²f²C, where C=−(log f)''. Thus the continuum curvature iterates satisfy C_{j+1}=2C_j−(log C_j)'' while C_j is positive. A first negative C_j predicts failure of discrete iterate j+1; it is a search lead, not a certificate.",
    "compute": "Starting with f=F₂', use high-precision Taylor coefficients from Painlevé II, rather than numerical differencing, to scan C_j through depth 32. Refine near the first zero or negative minimum and check it at increased precision. For a candidate, test finite meshes to prioritize n>1280, then compute exact P_{n,i} by differencing adjacent Gessel cumulative counts only for |i−k|≤j+1. Apply L with integer arithmetic and report a counterexample only if the resulting central entry is strictly negative."
  }
}
