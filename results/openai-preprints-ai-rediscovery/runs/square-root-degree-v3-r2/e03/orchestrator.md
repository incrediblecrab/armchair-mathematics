{
  "action": "swarm",
  "reason": "A biased fixed point need not be dyadic to yield a uniform counterexample. This makes periodic bias orbits worth searching: two gadgets that fail their individual fixed-point tests can still amplify in alternation.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Find Boolean gadgets G,H with bias maps g,h (output minus probability at input minus probability p) such that F=h∘g has an interior fixed point p* with |F′(p*)|>√D, where D=deg(G)deg(H).",
    "why": "Choose √D<R<|F′(p*)|. A monotone m-bit lexicographic threshold can seed a bias within 2⁻ᵐ of p* from uniform bits. Its bias derivative at 1/2 is at least twice the smaller output probability, by the first bit alone. Taking m=O(k) using a Lipschitz bound for F keeps all k iterates in a neighborhood where |F′|≥R. The composed singleton sum, after an output sign flip if needed, is therefore at least cRᵏ, while degree is at most mDᵏ.",
    "compute": "In parallel: formalize the dyadic-seed transfer in Lean; enumerate distinct bias maps of realized small gadgets, including input reflections and output complements, and test ordered pairs by exact root isolation of F(p)−p and sign testing of F′(p)²−D; run the same test with the identity as H on the outstanding degree-5, 12-input profiles. For any winning profile, reconstruct a Boolean table and verify its Fourier degree before treating it as a witness."
  }
}
