{
  "action": "swarm",
  "reason": "Three tests can distinguish a universal obstruction from a genuine counterexample: bound the weaker marginal, search physical channels directly, and analyze perturbations of classical copying. The copying strategy attains equality, so numerical near-equality alone is not evidence of sharing.",
  "hypothesis": {
    "idea": "A qubit marginal with two largest Bloch singular values satisfying s₁²+s₂²≤1 may already be unable to beat the binary RAC benchmark for any n≥4. Three-qubit CHSH monogamy applied to the normalized Choi state forces at least one receiver into this class.",
    "why": "For a marginal with Bloch matrix T, optimizing its measurements and code gives score 1/2+F_n(T)/(2n), where F_n(T)=max_{‖m_y‖≤1} E_ε‖TᵀΣ_y ε_y m_y‖ for independent uniform signs. The classical comparison is c_n=E_ε|Σ_y ε_y|. By singular-value monotonicity, the weaker marginal is bounded by the spheroid T=diag(a,√(1−a²),√(1−a²)), with 1/√2≤a≤1. Proving F_n(T)≤c_n on this one-parameter family would settle the target.",
    "compute": "First, seek that inequality, using F_n(T)≤a√n to discard a≤c_n/√n. Independently search actual two-output channels at n=4 with one common code and both scores optimized, rather than treating a spheroid violation as a protocol. Third, expand about a=1 for even n, retaining the balanced sign strings: their signed sum vanishes at the copying point, so they can contribute at first order. Send any strict physical candidate to exact Choi, POVM, and score verification."
  }
}
