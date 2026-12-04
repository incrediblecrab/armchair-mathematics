{
  "action": "deepen",
  "reason": "For the boundary series A, cyclicity of 1 for W and commutation of A with W make dist(1, ran A) an exact test: it is positive iff ker A* is nonzero. This avoids the separator norm loss and tests one fixed target at every depth. A positive result would rule out W as a counterexample, not prove P.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Compute ε_m = inf_{x ∈ L_{3^m}} ‖1 − Ax‖ using the full residual, not its cylinder compression. Cylinder density gives ε_m ↓ dist(1, ran A), so the goal is to decide whether inf_m ε_m > 0.",
    "why": "For j ≥ m, translation by 3^j preserves every level-m cylinder, so D_j x = x·D_j 1 there. For j < m, only a wrap across the level-m cut sees the tail weight. This suggests an exact finite least-squares problem retaining the tail energy that compression discards.",
    "compute": "Derive Ax on cylinder inputs in the head–tail decomposition using the three tail functions 1, D_m 1, and ∑_{j>m} c_j D_j 1. Compute their Gram matrix from the digit recursion. Use the resulting quadratic form to seek either a uniform positive lower bound for ε_m or explicit cylinder inputs with residual tending to zero; finite-depth positivity alone decides nothing."
  }
}
