{
  "action": "team",
  "reason": "The zero-force case already contains the classical 3D global regularity problem. The first round should check that reduction and look for a formal mismatch or a forced-data obstruction before attempting a global estimate.",
  "direction": null,
  "hypothesis": {
    "idea": "The key distinction is whether the Lean statement encodes the intended PDE exactly and whether forcing creates an obstruction absent in the unforced case.",
    "why": "A proof of P must cover zero force, but a counterexample to P need not use zero force. In particular, nonzero divergence of the force is not by itself a contradiction: pressure can absorb a gradient force.",
    "compute": "Run three independent checks: (1) prove in Lean that zero force is admissible and specialize P to arbitrary admissible unforced data; (2) inspect the elaborated equation, MemLp predicate, and derivative domains for any mismatch with the stated conventions; (3) derive the pressure Poisson equation at t = 0 and test whether it imposes a compatibility condition not guaranteed by admissibility, using pure gradient forces as a control."
  }
}
