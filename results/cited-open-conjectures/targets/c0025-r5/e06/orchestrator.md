{
  "action": "team",
  "reason": "The 64 semisimple classes already computed for ²E₆(2) can screen nonparabolic actions without repeating the enumeration. In parallel, the split E₆(2) parabolics admit an exact calculation, and sporadic actions lacking subgroup fusions can be tested from permutation characters.",
  "hypothesis": {
    "idea": "Test three gaps: nonparabolic stabilizers of ²E₆(2), starting with F₄(2) and Fi₂₂; the remaining split E₆(2) maximal parabolics; and unresolved sporadic actions of known degree and permutation rank.",
    "why": "For a nonparabolic stabilizer, an absent semisimple part excludes every element with that part, but a present part does not settle its unipotent extensions. For parabolics the semisimple test is exact. For sporadics the zeros of the coset character decide the action even without a class fusion.",
    "compute": "1. Compare odd-order characteristic polynomials on the 27-dimensional module for the parent and stabilizer, using full preimages so central scalars are accounted for. Sum c₂²/c over incompatible parent classes; if this floor is at most 89/325, resolve the remaining classes by fusion. 2. Enumerate the split E₆(2) semisimple orbits once and mark all six node-deletion Levis in the same pass. Check mass one and recover the known P₁ fraction before scoring the other nodes. 3. Enumerate feasible sporadic coset characters π=1+Σaᵢχᵢ using degree, rank 1+Σaᵢ², nonnegative integral values and power-map cycle constraints. Exclude an action if every candidate clears the bound; verify any candidate below it is the actual coset character before reporting its zero classes and the exact negative integer 325D−89|G|."
  }
}
