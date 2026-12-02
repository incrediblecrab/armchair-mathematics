{
  "action": "team",
  "reason": "For a parabolic action, whether an element fixes a point depends only on its semisimple part. This gives an exact search across several untested exceptional groups without requiring subgroup class fusions.",
  "hypothesis": {
    "idea": "Test every maximal parabolic type in three parallel searches: F₄(2) and F₄(3), split E₆(2), and twisted ²E₆(2).",
    "why": "Work in the simply connected cover, whose center fixes every flag. For g = su, if s lies in a rational parabolic P, then P ∩ C(s) is a rational parabolic of the connected centralizer. Its fixed-point group contains a Sylow p-subgroup of C(s)ᴳʳ, where the superscript denotes rational points. Thus u can be conjugated into P while keeping s fixed. The converse follows from Jordan decomposition.",
    "compute": "Enumerate rational semisimple classes as Frobenius-stable Weyl orbits using representatives of rational maximal tori. For each parabolic type separately, mark the ambient orbits occurring in its rational Levi. Each unmarked orbit contributes exactly |C|ₚ²/|C| to δ, where C is the finite rational centralizer: |C|ₚ² counts its unipotent elements. Check that the weights of all orbits sum to 1, then compare the unmarked sum with 89/325 by cross multiplication. Retain the parabolic type and unmarked centralizer list for any strict violation."
  }
}
