{
  "action": "deepen",
  "reason": "The reported exact results through order 75 favor the conjecture. Orders 76–85 target the next predicted change of minimizing comet, where comparing a candidate against the wrong comet could suggest a false counterexample.",
  "hypothesis": {
    "idea": "Throughout orders 76–85, every tree attaining the minimum gap is a balanced double comet, including at the predicted transition from k=12 to k=13.",
    "why": "Unequal broom heads admit a direct gap bound independent of handle length. If their leaf counts are p>q≥3, the larger hub gives λ₁≥√(p+1). Deleting that hub and applying interlacing gives λ₂≤q/√(q−1), the spectral radius of the q-leaf broom with a semi-infinite handle. This leaves the witnessing-edge screen to focus on positive defects.",
    "compute": "For each order, isolate the two largest eigenvalues of every balanced comet and certify the winning gap first. Run the witnessing-edge screen with equal limb radii allowed; use the unequal-head bound wherever it separates, and rank unresolved joins by exact Sturm counts. Report a counterexample only with a rebuildable tree and a rational gap upper bound strictly below the certified lower bound for every same-order comet."
  }
}
