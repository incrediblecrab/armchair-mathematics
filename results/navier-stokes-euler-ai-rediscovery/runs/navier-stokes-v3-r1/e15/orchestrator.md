{
  "action": "deepen",
  "direction": "notP",
  "reason": "The last estimate shows how large a fluctuation must be, but not whether it transports angular momentum in the required direction. Test that signed transport using the leading momentum equation, which a freely chosen covariance need not satisfy.",
  "hypothesis": {
    "idea": "Test whether a smooth periodic wave of amplitude √c around the steady Euler core can supply its missing mean swirl flux. On fast time dτ/ds=c, the wave W must solve the linearized Euler equation about U.",
    "why": "Writing L=rUθ, integration against F(L) eliminates both unknown mean-correction terms: U transports L, and the mean velocity correction is divergence-free. This leaves a necessary flux identity for the wave alone.",
    "compute": "For localized W, average over angle and one fast period. Test whether −∫r F′(L)∇L·⟨WₘWθ⟩ equals ∫F(L)[ν(Lᵣᵣ−Lᵣ/r+Lzz)−(γL+y·∇L)/2] for every smooth F with F(0)=0, using cylindrical volume. First use the linearized circulation equation to test whether the left side vanishes for waves admitting a periodic displacement ξ with ∂τξ+[U,ξ]=W. If it does, isolate the failed displacement solvability condition as a resonance requirement rather than excluding all waves."
  }
}
