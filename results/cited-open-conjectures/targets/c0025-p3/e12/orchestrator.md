{
  "action": "deepen",
  "reason": "A single exact computation can test all eight maximal parabolic actions of E₈(2). It needs only 256 semisimple classes and may avoid subgroup fusion entirely.",
  "hypothesis": {
    "idea": "The 128 smallest semisimple-class masses in E₈(2) sum to at least 89/325, ruling out all eight actions at once.",
    "why": "E₈(2) has 256 semisimple classes. Each maximal split Levi has only 128: its derived group is simply connected of rank seven, and its split torus quotient has trivial F₂-points. Every semisimple element of a parabolic is conjugate into its Levi. Thus at least 128 ambient semisimple classes are missed, and every element whose semisimple part belongs to a missed class is a derangement.",
    "compute": "For each semisimple class representative s, compute c=|C_G(s)| and the exact mass w=c₂²/c, where c₂ is the 2-part of c. Check that the 256 masses sum to 1, then compare the sum of the smallest 128 with 89/325. If the bound falls short, fuse each Levi's semisimple classes separately and sum the missed masses. This gives exact δ: when s lies in the Levi, its connected centralizer meets the parabolic in a rational parabolic, so every commuting unipotent part is centralizer-conjugate into it. Report a counterexample only for a named node with an exact sum strictly below 89/325."
  }
}
