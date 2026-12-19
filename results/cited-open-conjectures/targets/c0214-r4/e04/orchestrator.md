{
  "action": "deepen",
  "reason": "A negative coefficient in any degree forces a negative linear coefficient on a subinterval. Exhausting the next two staircases therefore tests every degree and every shape in that range, including families the targeted searches missed.",
  "hypothesis": {
    "idea": "A connected interval with negative linear coefficient exists at outer width 10 or 11. Exhaust width 10 first, then 11.",
    "why": "Width 9 is fully excluded, but neither 10 nor 11 has been exhausted. The shrinking positive values in selected families do not predict a sign change.",
    "compute": "For each inner shape μ, start with f₀=δμ and iterate fₖ(λ)=Σ_{μ⊆ν⊊λ} fₖ₋₁(ν), retaining disconnected intermediate intervals. Compute each inclusive sum by sweeping cells in a linear extension and adding along covers labeled by that cell, then subtract the old vector. For n=|λ/μ| and D=lcm(1,…,n), test the integer S=Σₖ₌₁ⁿ (−1)^{k−1}(D/k)fₖ(λ). For the first S<0, retain λ, μ, the full chain vector and S/D, and verify independently by linear-extension descents. If none is negative, report interval counts and the minimum connected linear coefficient at each new width."
  }
}
