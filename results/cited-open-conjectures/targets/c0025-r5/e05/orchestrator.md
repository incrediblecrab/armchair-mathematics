{
  "action": "deepen",
  "reason": "The four maximal parabolic actions of ²E₆(2) remain untested. All four can be decided exactly from the same 64 semisimple classes, without a subgroup class-fusion table.",
  "hypothesis": {
    "idea": "Test whether any maximal parabolic of ²E₆(2) gives a strict counterexample. Work in the simply connected cover: its center lies in every parabolic, so the derangement proportions are unchanged.",
    "why": "For a rational parabolic P with Levi L, an element su fixes a coset of P exactly when its semisimple part s is conjugate into L. Indeed, once s lies in L, its connected centralizer meets P in a rational parabolic containing a Sylow 2-subgroup of the finite centralizer. Thus u can be conjugated into P while keeping s fixed.",
    "compute": "Enumerate the 64 Frobenius-stable Weyl orbits on odd-order torus elements. For each Levi, mark the parent orbits hit by its Frobenius-stable Levi Weyl orbits. For each unmarked representative s, compute its finite centralizer order c and add (c₂)²/c, where c₂ is the 2-part of c. Check that the weights over all 64 orbits sum to 1. Report the unmarked orbits and exact sum for each parabolic; only a sum strictly below 89/325 qualifies."
  }
}
