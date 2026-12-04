{
  "action": "deepen",
  "reason": "The dipole obstruction concerns higher time derivatives of a localized force. An affirmative reduction to a periodic estimate may need no time derivatives of that force at all.",
  "direction": "P",
  "hypothesis": {
    "idea": "Test whether P follows from a finite-time periodic H¹ bound depending only on viscosity, period, time horizon, initial H¹ norm and the L²ₜL²ₓ norm of the force.",
    "why": "For each s before a putative breakdown time T, the localized force need only agree with the original construction through s. Cutting it smoothly to zero between s and T costs nothing in L²ₜL²ₓ, even if its time derivatives diverge as s approaches T.",
    "compute": "Localize the velocity solenoidally across a fixed regular annulus and periodize it. Prove an L²ₜL²ₓ bound for the induced force independent of s, estimating the annular pressure gradient from local spatial regularity and global kinetic energy. Then apply the proposed periodic estimate through s and use the resulting L∞ₜL⁶ₓ bound in the core to exclude a singular point by local regularity. Keep the periodic estimate explicit as an unproved hypothesis."
  }
}
