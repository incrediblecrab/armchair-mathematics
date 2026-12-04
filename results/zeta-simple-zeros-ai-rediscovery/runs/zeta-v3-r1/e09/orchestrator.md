{
  "action": "team",
  "direction": "bound",
  "reason": "κ = 0 remains the only verified lower bound. Keep both directions active: advance the shifted mollifier diagonal for a positive bound, and simplify the κ ≤ 1 route by seeking a sign change rather than certifying a simple zero. The ceiling needs only one positive-height zero of any multiplicity.",
  "hypothesis": {
    "idea": "Split into three Lean targets: the shifted diagonal Euler product; the theta-integral identity for Mathlib’s completed zeta; and a certified sign change between heights 0 and 16 for X(1/2+it), where X(s)=1+s(s−1)completedRiemannZeta₀(s).",
    "why": "The unshifted diagonal minimum does not control derivatives in the shifts. The theta identity serves two independent purposes: it connects the existing Jensen denominator estimate to the actual zeta function, and it makes X real on the critical line. Opposite endpoint signs would then give a zero by the intermediate value theorem, with no derivative estimate or uniqueness certificate.",
    "compute": "For the diagonal, prove the local factor 1−p^(−1−a−u)−p^(−1−b−v)+p^(−1−u−v), then extract ζ(1+u+v)/(ζ(1+a+u)ζ(1+b+v)) and bound the residual product near zero. For the theta bridge, split the modified Mellin integral at 1 and track the normalization under x↦1/x. For the sign test, truncate the theta sum and integral with explicit tail bounds, then use rational interval quadrature to certify X(1/2)>0 and X(1/2+16i)<0. Treat these signs as targets until checked in Lean."
  }
}
