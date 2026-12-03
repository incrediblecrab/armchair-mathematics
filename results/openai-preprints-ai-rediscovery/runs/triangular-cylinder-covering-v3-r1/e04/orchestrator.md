{
  "action": "deepen",
  "reason": "The tetrahedral half-cost cover forces any sharp dominated-projection measure to saturate six open edge-base triangles. Small tilts of those six axes give constraints throughout the triangles, not just on the three middle slices. This tests all nearby oblique directions without enlarging the tile menu.",
  "direction": "bound",
  "hypothesis": {
    "idea": "On each saturated triangle, the second moment of fiber height must be strongly concave in both physical base coordinates. Test whether the six resulting moment functions can come from one measure with the forced middle-slice disk limits.",
    "why": "Write z=b+h e for a unit edge axis e. For unit v perpendicular to e, domination along e+δv implies that the pushforward under z↦b−δhv is bounded by (1+δ²)^(-1/2) db. At δ=0 there is equality on the saturated triangle. Testing against a nonnegative smooth function supported inside it, adding the inequalities at ±δ and taking the second difference gives ∂²_v M₂ ≤ −1 distributionally, where M₂ db is the pushforward of h² dμ under z↦b. Thus M₂(b)+‖b‖²/2 is concave.",
    "compute": "First prove the finite-tilt test inequality with the exact Jacobian. Then combine concavity bounds on all six triangles with the known short-coordinate marginals and weak middle-slice limits. Seek an exact joint moment contradiction or a compatible moment profile. A contradiction excludes a sharp dual measure; it does not by itself prove notP."
  }
}
