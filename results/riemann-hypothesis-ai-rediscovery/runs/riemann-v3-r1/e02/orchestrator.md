{
  "action": "extremes",
  "reason": "The verified strip reduction gives no quantitative exclusion near the critical line. Target a zero-free rectangle at low height, including its edge at Re(s) = 1/2. This would restrict possible counterexamples without assuming either answer.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove in Lean that ζ(s) ≠ 0 whenever 1/2 ≤ σ = Re(s) < 1 and t² ≤ 1/2, where t = Im(s).",
    "why": "Centering the fractional part in Euler summation gives ζ(s) = (s+1)/(2(s−1)) − s∫₁^∞ ({x}−1/2)x^(−s−1) dx. Since |{x}−1/2| ≤ 1/2, the integral has norm at most 1/(2σ). A zero would therefore force σ|s+1| ≤ |s||s−1|.",
    "compute": "Establish the centered identity by partial summation for Re(s) > 1 and analytic continuation to Re(s) > 0 away from 1. Then contradict the necessary inequality by squaring: σ²|s+1|² − |s|²|s−1|² = 4σ³ − (1−σ)²t² − t⁴ ≥ 1/2 − 1/8 − 1/4 = 1/8."
  }
}
