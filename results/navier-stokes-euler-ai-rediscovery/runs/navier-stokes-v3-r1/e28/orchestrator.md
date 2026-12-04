{
  "action": "deepen",
  "direction": "P",
  "reason": "Test whether it suffices to prove global existence for zero initial velocity and arbitrary admissible force. The preparation step has an explicit formula; the decisive issue is whether an arbitrary `NSGlobalSol` witness can be joined to the prepared branch.",
  "hypothesis": {
    "idea": "Take a short-time classical solution U for the original data. Choose a smooth time cutoff χ equal to one near zero and vanishing before the branch ends. Set a=χu₀ and w=U−a, keeping the pressure. Then w starts at zero and its force is F=f−∂ₜa+νΔa−(a·∇)U−(U·∇)a+(a·∇)a. Extend F by f after the cutoff.",
    "why": "Every cross term contains a rapidly decreasing spatial factor from a, so admissibility need not require U itself to be rapidly decreasing. If a global zero-data witness agrees with w through the cutoff, its velocity agrees with U on an open overlap, where the pressures differ only by a function of time.",
    "compute": "Prove the mixed-derivative decay bounds for F using short-time bounds for U. Then test uniqueness only on the preparation interval, for this zero-data witness against w. Do not assume a global energy inequality or strong L² trace from the fields of `NSGlobalSol`. If uniqueness cannot be derived, isolate it as the missing hypothesis rather than claiming the reduction."
  }
}
