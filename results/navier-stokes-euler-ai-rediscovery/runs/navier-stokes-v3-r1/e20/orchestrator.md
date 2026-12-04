{
  "action": "deepen",
  "direction": "P",
  "reason": "The cutoff certificate loses a factor of two per L⁵ slab, even when a large trial velocity mainly transports the error without amplifying it. Test whether a critical energy estimate can replace slab counting with the actual growth rate of the linearized equation.",
  "hypothesis": {
    "idea": "For a smooth solenoidal trial w and error e = u − w, test the projected error equation in homogeneous H¹ᐟ². Keep the two terms linear in e as a signed quadratic form. While ‖e‖Ḣ¹ᐟ² < cν, viscosity can absorb the cubic error term.",
    "why": "Constant transport contributes zero to this quadratic form. Seek an upper growth rate bounded by C(‖∇w‖∞ + ‖∇²w‖₃), so the certificate charges spatial variation rather than velocity magnitude.",
    "compute": "Derive a bootstrap threshold for the initial error and the projected equation residual in L²ₜḢ⁻¹ᐟ². Test it on w_R(x,t) = a(t)W(x/R) with fixed smooth compactly supported a and solenoidal W: the integrated growth bound scales as R⁻¹, whereas the fifth power of the spacetime L⁵ norm scales as R³. Check whether one fixed nonzero force perturbation is certified for all large R. Then identify what bound on the signed growth rate is still missing for general cutoff trials."
  }
}
