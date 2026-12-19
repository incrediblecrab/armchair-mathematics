{
  "action": "team",
  "reason": "Test the remaining maximal parabolics of split E₆(2), E₇(2), and E₈(2) in parallel. There are only 64, 128, and 256 semisimple classes, respectively. One enumeration per group decides every node exactly, including actions that missing-prime bounds cannot settle.",
  "hypothesis": {
    "idea": "A parabolic may meet enough semisimple classes at q = 2 to violate the bound. Test their masses rather than estimating fixation from Weyl group elements alone.",
    "why": "For these simply connected groups, semisimple centralizers are connected. If s lies in a rational parabolic P, then C_G(s) ∩ P is a rational parabolic of the centralizer. Every rational unipotent element commuting with s is therefore centralizer-conjugate into P. Thus su fixes a coset of P exactly when s does.",
    "compute": "For each node i, enumerate the rational maximal tori of its Levi and mark the ambient semisimple classes they meet. An unmarked class with centralizer order c contributes exactly c₂²/c to δ, where c₂ is the 2-part of c. Check that all class masses sum to 1 and reproduce the known E₆(2)/P₁ value 109708076/272449359. For any negative 325D−89|G|, report the node, unmarked class identifiers and centralizer orders, and D=|G|δ."
  }
}
