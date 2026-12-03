{
  "action": "deepen",
  "reason": "Isolate the counting step that distinguishes simple zeros from all critical-line zeros. A closed-right-half rectangle is essential: a critical-line zero of order m ≥ 2 costs m in the target inequality, and the auxiliary function has order m−1 there, enough because m ≤ 2(m−1).",
  "direction": "bound",
  "hypothesis": {
    "idea": "Use the completed ξ-function and the homotopy Gᵤ = ξ + uξ′ for real u > 0. Prove a finite-rectangle comparison between the strictly right-hand zero counts of ξ and Gᵤ, retaining the outer-edge argument changes explicitly.",
    "why": "On the critical line ξ is real and ξ′ is purely imaginary. Thus Gᵤ cannot vanish there except at a multiple zero of ξ. After removing the persistent common factors, a simple line zero initially moves left as u increases: its displacement derivative at u = 0 is −1. Reflection pairs the off-line zeros.",
    "compute": "Formalize the comparison with multiplicities and deduce N−S ≤ 2·count(Gᵤ, closed right rectangle) plus an explicit outer-edge term. First prove the finite-height inequality at endpoints free of boundary zeros; do not assume the edge term is negligible or claim a positive density before bounding it."
  }
}
