{
  "action": "deepen",
  "direction": "notP",
  "reason": "The last reduction locates breakdown in a bounded ball but leaves the force spatially noncompact. Cutting off the force alone need not preserve breakdown. Instead, test whether one can preserve the singular velocity inside the ball and confine the change in the equation to a regular annulus.",
  "hypothesis": {
    "idea": "If P fails, there is a zero-data counterexample with force compactly supported in both space and time.",
    "why": "A divergence-corrected spatial cutoff can agree exactly with the strong solution near the blowup point and vanish outside a larger ball. The decisive issue is whether its annular force extends smoothly through the breakdown time T. Exterior velocity bounds alone do not control all time derivatives of the harmonic part of the pressure.",
    "compute": "Set w = χu − B(∇χ·u), with B an annular Bogovskii right inverse. Compute the momentum residual modulo pressure gradients, isolating the terms involving the interior contribution to pressure. Test whether a pressure choice gives the residual smooth one-sided jets at T on the annulus. If so, extend the force past T and apply witness comparison; if not, exhibit the first uncontrolled term rather than assuming exterior smoothness through T."
  }
}
