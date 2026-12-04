{
  "action": "deepen",
  "reason": "The terminal criterion does not distinguish velocity concentration from pressure generated outside the ball. A velocity-only criterion would identify what a counterexample must concentrate at every small radius, without assuming a Type-I bound.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Prove that one radius with r⁻²∫_{Qᵣ}|U|³ < ε(ν) implies U ∈ L⁵(Qᵣ/₂), provided the rescaled L² force is small. Impose no smallness condition on pressure.",
    "why": "The local Stokes pressure projection replaces the uncontrolled harmonic pressure term by a harmonic velocity correction. On an interior ball, its L³ₜL∞ₓ norm is controlled by the local L³ velocity; the energy bound separately gives a finite, not necessarily small, L∞ₜL∞ₓ norm for recovering U.",
    "compute": "Rescale Qᵣ to Q₁; the force norm becomes r¹ᐟ²‖g‖_{L²(Qᵣ)}, which vanishes uniformly as r shrinks. Derive the projected local energy inequality and track the harmonic correction under cylinder contraction. Use only its small L³ₜL∞ₓ norm in the iteration, reserving its finite supremum for the final L⁵ conclusion. If this closes, take the contrapositive at the terminal point; it gives a velocity lower bound, not a proof of P."
  }
}
