{
  "action": "deepen",
  "reason": "The Tits action attains equality, but the binary unitary line calculation does not exclude higher-dimensional isotropic subspaces. One exact fixed-point test covers every such dimension at once.",
  "hypothesis": {
    "idea": "Test PSU_n(2) on totally isotropic k-spaces for 4 ≤ n ≤ 24 and 2 ≤ k ≤ floor(n/2), including maximal isotropic spaces.",
    "why": "For a self-dual irreducible factor of degree d and multiplicity m, the attainable invariant isotropic dimensions are d·j for 0 ≤ j ≤ floor(m/2): over the extension field the unipotent part fixes a full isotropic flag. A pair of distinct dual factors of degree d and multiplicity m contributes d·j for 0 ≤ j ≤ m by taking subspaces on one side of the pairing. Thus a k-space is fixed exactly when k is a sum of attainable dimensions from the primary components.",
    "compute": "Weight the primary multiplicities by the exact unitary cycle index, retaining determinant one before normalizing; quotienting by scalars does not change fixed subspaces. Sum the weights for which k is unattainable. Check the calculation against the known k=1 value 19/45 at n=4. Report the grid minimum and its parameters; for any value below 89/325, verify it independently by summing the sizes of classes on which the parabolic permutation character vanishes."
  }
}
