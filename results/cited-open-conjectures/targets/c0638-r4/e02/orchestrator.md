{
  "action": "deepen",
  "reason": "The five drifting-edge checks sampled isolated points to the right of \(2\\sqrt n\). A consecutive scan on the left tests every adjacent triple there, without assuming the weakest gap follows a smooth family.",
  "hypothesis": {
    "idea": "Test whether the exact relative gap D(n,k)/P(n,k)² becomes negative below the edge, including as n passes through consecutive squares.",
    "why": "Leading asymptotics for individual masses do not determine their discrete curvature. Scanning consecutive k and n avoids missing a reversal when the location of the minimum shifts by one.",
    "compute": "Start with every 2 ≤ n ≤ 256 and 2 ≤ k ≤ floor(2√n), k < n; then double the cutoff as budget permits. Batch the exact Gessel determinant coefficients by j to obtain A(n,j) = (n!)²[zⁿ]F_j. Difference adjacent A values before forming D, and rank gaps by exact cross-multiplication. For the first negative gap, report n, k, all three integer masses and D, and independently recompute the masses by RSK hook sums if feasible. If none is negative, report the completed range and its exact minimizer."
  }
}
