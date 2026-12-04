{
  "action": "synth",
  "direction": "bound",
  "reason": "The pressure reversals defeat a sign estimate on every pre-doubling interval. They do not test whether exterior pressure cancels between successive doublings of the axial stretch. Use the Euler momentum equation to measure that cancellation on one evolving solution.",
  "hypothesis": {
    "idea": "Write the exterior contribution to the axial pressure Hessian as a time derivative plus a stress supported on one annulus. For axial strain s = J′/J, the identity s′ = −s² − p_zz then gives an equation for a corrected strain without the far-field pressure term.",
    "why": "At fixed cutoff radius the time derivative telescopes exactly. When the radius changes, the difference between the two momentum tests is localized. This separates genuine cancellation from any assumption about the sign of the exterior pressure.",
    "compute": "On a smooth Sobolev branch set K = ∂zz(1/(4π|x|)). Choose a radial cutoff χ_R equal to zero inside R and one beyond 2R, and set φ_R = curl(χ_R x × ∇K)/2. Verify that φ_R = ∇K beyond 2R and that M_R = ∫u·φ_R satisfies M_R′ = ∫_{|x|>2R}(u⊗u):D²K + ∫_{R<|x|<2R}(u⊗u):∇φ_R. Subtract ∇(χ_R K) from the test in M_R to bound |M_R| by C R^(−5/2) times the annular velocity L² norm. At successive J-doublings, retain the cutoff-change terms explicitly and test whether their sum and the time-integrated annular stresses are lower order than the strain gain, or can match it under Euler scaling."
  }
}
