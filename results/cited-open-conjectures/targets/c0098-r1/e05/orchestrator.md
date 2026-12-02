{
  "action": "deepen",
  "reason": "At p=19 the three-axis construction has 21 directions; a counterexample needs at most 19. The structural reductions leave just three richest-line sizes. An unrestricted search here tests whether the two-direction gap survives outside the monomial family.",
  "hypothesis": {
    "idea": "Test whether a 19-point counterexample extends a largest planar section T through a richest line of size k=3, 4, or 5.",
    "why": "Two outside points must see T in heavily overlapping sets of directions. This gives an exact pruning rule before searching combinations of outside points.",
    "compute": "Normalize the richest line to the x-axis, T to z=0, one off-axis point of T to e₂, and one outside point to e₃. Enumerate axial sets up to affine equivalence and planar cores using the logged bounds for each r; the caps on nonaxial directions are 9, 9, 8 for k=3, 4, 5. Identify T with its xy-coordinates and put B=19−|D(T)|. For each further Q=(q,z), z≠0, retain it only if |(−T)∪((q−T)/z)|≤B: these are precisely the z-normalized directions from T to e₃ and Q. Backtrack over retained points, updating the full direction set after each addition. Report exhaustion counts by k, or certify a survivor with all 19 points, a nonzero affine-frame determinant, and the complete normalized difference set."
  }
}
