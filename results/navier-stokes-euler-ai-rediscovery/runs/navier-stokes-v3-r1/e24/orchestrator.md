{
  "action": "deepen",
  "reason": "The last ring calculation rules out the required torque when either μ or the orbital period varies near the ring. Test whether both can actually be constant. This checks a necessary condition on the steady core before attempting another wave construction.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Seek an analytic axisymmetric core with constant μ < 0 and period T, allowing a general positive-definite meridional Hessian rather than fixing it to the identity.",
    "why": "In coordinates s = r²/2 and z, the meridional motion is Hamiltonian with stream function ψ. For the sublevel disk D_c around its minimum ψ(s₀,0) = 0, constant period gives area(D_c) = Tc. Resonant twist then fixes the mean angular speed Ω₀ = M/(2s₀), giving a second, independent weighted-area identity.",
    "compute": "Set L(c) = M + μc and impose 2s ψ_ss + ψ_zz = μ(2bs − M − μψ), with k(Ω₀ − b)T = ±2π for a nonzero integer k. Expand area(D_c) = Tc and L(c) d/dc ∫_{D_c}(2s)⁻¹ ds dz = Ω₀T together with the PDE. Retain all free harmonic jet coefficients when eliminating variables. Target either a finite-order incompatibility for every allowed Hessian or a convergent local construction; compatible finite jets alone do not establish a core or a counterexample."
  }
}
