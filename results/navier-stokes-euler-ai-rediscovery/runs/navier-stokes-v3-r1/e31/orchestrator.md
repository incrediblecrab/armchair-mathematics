{
  "action": "deepen",
  "reason": "The packet estimates lose the sign of nonlinear transfer. Pursue P using a cancellation specific to Navier–Stokes: growth of the critical Ḣ½ energy requires interaction between opposite helicities.",
  "direction": "P",
  "hypothesis": {
    "idea": "Split vorticity as ω₊ + ω₋ by the sign of curl. The nonlinear term in the Ḣ½ energy balance is proportional to ∫u·(ω₊×ω₋). Set m = |ω₊×ω₋|/(|ω₊|+|ω₋|), with zero value when the denominator vanishes.",
    "why": "Hölder, Sobolev and viscous absorption should give continuation if ∫₀ᵀ‖m(t)‖₃² dt is finite. This tests overlap and misalignment at the same point, rather than charging the full vorticity norm.",
    "compute": "First prove the forced continuation estimate. Then symmetrize each mixed-helicity Fourier triad: its coefficient contains the difference of the two same-sign frequencies’ magnitudes. Test whether this gain controls the time-integrated signed transfer by energy and dissipation; if not, isolate the frequency regime that remains uncontrolled. The conditional criterion alone does not prove P."
  }
}
