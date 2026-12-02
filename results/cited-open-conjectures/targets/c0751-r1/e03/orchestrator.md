{
  "action": "deepen",
  "reason": "The two 32-vertex masks at n=85 admit a single rank test that covers every even split of every chord class. This tests the main unresolved case without first enumerating its matchings.",
  "hypothesis": {
    "idea": "For masks 0x262 and 0xc14, even multiplicity of every spatial secant direction forces every one-height lift to be affine. Such a lift has a plane normal with m=1.",
    "why": "Write z_i=ζ^i for a primitive 85th root. Within an endpoint-sum class, two lifted chords are parallel exactly when their slopes (h_i−h_j)/(z_i−z_j) agree. Even multiplicities therefore admit a pairing of equal slopes. Reduce the coefficient matrices, not the unknown real heights, by sending ζ to an element of order 85 in F_256. In characteristic two, the sum of all slopes in a class is a linear form in the heights lying in the row span of every pairing for that class.",
    "compute": "Subtract an affine height to pin three vertices to zero. For each mask, form the class-sum matrix over F_256 on the remaining 29 heights. Rank 29 certifies rigidity for every pairing at once: each pairing matrix then has full rank modulo 2 and hence in characteristic zero. Record the field representation, root, pins and a nonzero minor. If rank is deficient, branch on pairings in the smallest classes first, retaining all class-sum rows and pruning at rank 29. Recheck surviving branches over Q(ζ_85); modular rank deficiency alone is not evidence of a lift. For any explicit nonaffine candidate, count distinct dot products exactly at generic normals, generic normals perpendicular to each secant direction, and every nonzero cross product of two secants."
  }
}
