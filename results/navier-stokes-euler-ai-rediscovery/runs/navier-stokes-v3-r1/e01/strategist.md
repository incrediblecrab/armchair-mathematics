[
  {
    "idea": "Reduce P exactly to the case ν = 1 without rescaling space.",
    "why": "Leaving space unchanged preserves the divergence constraint and avoids a change of variables in the energy integral.",
    "compute": "For ν > 0, use unit-viscosity data u₀/ν and g(x,s) = ν⁻² f(x,s/ν). First check the force-decay estimate: the time rescaling costs at most max(1,ν⁻¹)^m in derivative order m, and 1+‖x‖+s ≤ max(1,ν)(1+‖x‖+s/ν). Treat K < 0 using the K = 0 bound. Then transport a solution (w,q) back by v(x,t) = ν w(x,νt), p(x,t) = ν² q(x,νt).",
    "progress_signal": "A first Lean checkpoint is preservation of AdmissibleForce under this rescaling, including at t = 0. The reduction is complete when P is proved equivalent to its ν = 1 specialization."
  },
  {
    "idea": "Isolate bounded energy from the global regularity question by quantifying how much energy an admissible force can supply.",
    "why": "If a candidate velocity satisfies the standard energy inequality, the stated force decay already suffices for a uniform energy bound. This is a conditional result; it does not assume that smoothness alone justifies integration by parts at infinity.",
    "compute": "Use m = 0 and K = 6 to bound ‖f(x,t)‖ by C(1+‖x‖)⁻³(1+t)⁻³. Prove the spatial factor is in L²(ℝ³), hence ‖f(·,t)‖₂ ≤ A(1+t)⁻³. For the scalar energy inequality E′ ≤ 2‖f‖₂√E, use 2√E ≤ 1+E and integrate, with no division by a possibly zero energy.",
    "progress_signal": "Check first that AdmissibleForce implies the explicit L² slice bound. The next lemma should give 1+E(t) ≤ (1+E(0)) exp(A/2), which supplies a strictly larger constant for bounded_energy."
  },
  {
    "idea": "Screen proposed self-similar counterexamples using a pressure-independent obstruction.",
    "why": "An admissible force has uniformly bounded spatial curl by m = 1, K = 0. Pressure cannot cancel any divergent curl in the momentum residual.",
    "compute": "Set s = T−t, y = x/√s and v = s⁻¹ᐟ²U(y). For R = (U+(y·∇)U)/2 + (U·∇)U − νΔU, check curl R(y) = s² curl f(√s y,T−s). Start with a divergence-free profile equal to (−y₂,y₁,0) near zero: there ΔU vanishes, the convection term has zero curl, and the third component of curl R is 2.",
    "progress_signal": "The concrete test gives 2 ≤ Cs² for every sufficiently small s > 0, ruling out that shrinking vortex for every admissible force. The general identity then screens any profile with curl R nonzero at even one point; passing the screen would not itself prove ¬P."
  }
]
