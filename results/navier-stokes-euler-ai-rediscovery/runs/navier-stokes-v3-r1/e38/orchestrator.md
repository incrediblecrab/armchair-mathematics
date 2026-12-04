{
  "action": "deepen",
  "direction": "P",
  "reason": "The pressure-free criterion requires cubic velocity concentration at every small radius, but does not say whether that concentration must involve all three velocity components. A one-component criterion would give a new way to find a good radius without requiring the full velocity to be small there.",
  "hypothesis": {
    "idea": "Write C(r)=r⁻²∫_{Qᵣ}|U|³ and Cₑ(r)=r⁻²∫_{Qᵣ}|U·e|³. Test whether, for each finite M, there is δ(M,ν)>0 such that C(r)≤M and inf_{|e|=1} Cₑ(r)<δ imply local L⁵ continuation when the scaled force is small. The direction e may change with r; no pressure bound is assumed.",
    "why": "In a rescaled limit with U·e=0, the stretching term in the equation for ω·e vanishes identically. The main obstacle to using that cancellation is compactness: the harmonic part of the velocity can oscillate rapidly in time even when C(1) is bounded.",
    "compute": "Argue by contradiction on unit cylinders. Use the local Stokes projection to seek strong L³ convergence of the corrected velocities. Pass to the curl equation: the harmonic self-interaction is a gradient, and the cross terms have one strongly convergent factor. Test whether the resulting scalar vorticity equation yields a good inner radius for the limit. To transfer that radius back, use the uniform bound θ⁻²∫_{Qθ}|h|³≤CMθ for the harmonic corrections rather than assuming they converge strongly."
  }
}
