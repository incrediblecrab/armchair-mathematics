{
  "action": "extremes",
  "reason": "The Tits action attains equality. A different place to look for a strict violation is an exceptional-group action where the stabilizer contains enough maximal torus types to fix more than 236/325 of the elements. Weyl groups give a finite screen for this possibility across field sizes.",
  "hypothesis": {
    "idea": "Test nonparabolic maximal-rank subsystem normalizers, including their rational twists, in F₄, ³D₄, E₆, ²E₆, E₇ and E₈.",
    "why": "Every element of a torus contained in H fixes a coset of H. For large q, regular semisimple elements dominate, so the Weyl-class mass of the torus types contained in one embedding predicts its fixed-point proportion. Do not pool types from different embeddings.",
    "compute": "For each embedding, sum 1/|C_W(wF)| over the distinct torus types wF it contains. Rank by this sum, then evaluate the leaders at explicit q in the simply connected cover, replacing each term by |T_reg|/(|T||C_W(wF)|). Regular elements lie in unique maximal tori, so this gives a rigorous lower bound on fixed-point mass. If it exceeds 236/325, compute the complete missed-class mass in the simple quotient for the exact certificate. A lower score does not exclude the action."
  }
}
