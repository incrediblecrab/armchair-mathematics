{
  "action": "team",
  "reason": "Neither direction is settled. The last two epochs pursued bounds; this round should test two global routes to P and one finite certificate for notP.",
  "direction": null,
  "hypothesis": {
    "idea": "For P, pursue constrained Hardy fits and, independently, real-rooted Jensen polynomials for Ξ(t) = cayleyFilledXi(1/2 + it). For notP, prove that every right-strip zero yields a strict boundary-gap certificate with rational data.",
    "why": "The Hardy route needs both model error and cutoff error to vanish. The Jensen route avoids fitting: the rescaled Jensen polynomials converge locally uniformly to Ξ, so real-rootedness along an unbounded sequence of degrees would suffice by Hurwitz. For notP, an isolated zero has a rational rectangle around it with positive boundary minimum and a rational interior sample below that minimum.",
    "compute": "1. For growing K, minimize the model residual norm plus ‖Q‖∞/(2√K), with Q(0)=1. Prove this bounds the true residual norm; the target is a sequence tending to zero, not another finite improvement. 2. Formalize the Jensen–Hurwitz implication and seek an interlacing argument valid at unbounded degrees using the theta moments. 3. Formalize the rational-rectangle converse to notP_of_boundary_gap. Use a derivative bound L and a boundary mesh of covering radius h: each certified mesh lower bound must exceed the interior upper bound by more than Lh."
  }
}
