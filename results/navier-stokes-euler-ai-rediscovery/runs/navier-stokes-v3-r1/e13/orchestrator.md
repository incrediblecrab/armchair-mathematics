{
  "action": "deepen",
  "reason": "The packet ansatz failed the projected momentum equation at leading order. A localized steady Euler profile cancels that term exactly. The next test is whether its first viscous correction exists, not whether it passes another energy balance.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Test a concentrating core u(x,t)=λ[cU(λx)+W(λx)], with λ=(T−t)⁻¹ᐟ², c=λ^γ and 0<γ<1/2. Start with a smooth compactly supported axisymmetric steady Euler profile U with nonzero swirl, but allow a nonaxisymmetric correction W.",
    "why": "The core can grow while its kinetic energy decreases. Rotational averaging preserves the linearized momentum equation, so a necessary test for any W is available from the angular momentum of U.",
    "compute": "At order λ³c, derive Π[(U·∇)W+(W·∇)U]=νΔU−((1+γ)U+y·∇U)/2, where Π is the Leray projection. Average W over rotations and set L=rUθ, M=rWθ. Follow a U-trajectory starting at a nonzero extremum of |L|. Steady Euler transports L, so the trajectory stays in that compact extremal set. Test whether the correction equation forces d(sgn(L)M)/ds ≤ −γ|L|/2 there, contradicting boundedness of M. This would exclude this profile class, not all blowup."
  }
}
