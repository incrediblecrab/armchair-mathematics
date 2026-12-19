{
  "action": "team",
  "reason": "A five-colour witness proves existence; ruling out four colours is the harder half. A direct search and a gadget construction can attack that obstruction independently.",
  "hypothesis": {
    "idea": "Test three routes in parallel: enumerate small connected cubic graphs, search for a cubic gadget that copies a colour to several terminals so five pairwise inequalities can be wired as a K5, and mutate graphs while preserving a planted five-colour witness.",
    "why": "Each vertex chooses one equal pair among its three neighbours. Contract all chosen equalities, then impose inequalities on original edges and between each pair's class and its third neighbour. A fixed choice admits four colours exactly when this quotient is loopless and four-colourable. One high-chromatic quotient is not enough: every alternative choice must also fail.",
    "compute": "For enumeration, test four-colour feasibility first and check unrestricted feasibility only on failures. For gadgets, tabulate exact terminal relations under four colours before composing them. For planted graphs, retain only simple connected cubic mutations preserving the witness. For any hit, return the edge list, a verified colouring, and a checkable UNSAT proof for the direct four-colour encoding."
  }
}
