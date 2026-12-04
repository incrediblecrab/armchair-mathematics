{
  "action": "deepen",
  "direction": "notP",
  "reason": "A failure of P would force a periodic rough-data trajectory to lose continuation. Seek a necessary signature of that failure that distinguishes nonlinear concentration from unbounded velocity caused by rough forcing alone.",
  "hypothesis": {
    "idea": "At a first failure time T of periodic CₜL⁴ continuation, some point x has a positive lower bound, at every sufficiently small radius r, for r⁻²∫_{Qᵣ(x,T)} (|U|³ + |p − ⟨p⟩_{Bᵣ}(t)|³ᐟ²).",
    "why": "It suffices for smallness on one cylinder to imply finite L⁵ spacetime norm on the inner cylinder; pointwise boundedness is not needed. If every point admitted such a cylinder, a finite cover of the terminal time slice would give a Serrin restart and contradict failure.",
    "compute": "Subtract the linear Stokes response z. Under parabolic rescaling its L∞ₜL⁶ₓ norm is O(r¹ᐟ²), and the rescaled force has L² norm r¹ᐟ²‖g‖_{L²(Qᵣ)}. Prove the one-cylinder L⁵ estimate for U−z, retaining the mixed stresses and harmonic pressure, then justify the restart at T. This would give a necessary condition, not a counterexample."
  }
}
