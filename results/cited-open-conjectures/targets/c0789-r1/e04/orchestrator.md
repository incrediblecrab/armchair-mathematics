{
  "action": "deepen",
  "reason": "At s=15, dihedral symmetry on the 16 pencil vertices gives a search with only seven nonfixed factor orbits. Fixed-point counts force every one of those orbits to contain a reflection-symmetric seed. This reduces enumeration without assuming that any signing preserves the symmetry.",
  "hypothesis": {
    "idea": "Search for a signable (121,16,2) biplane whose factor set on K₁₆ is invariant under x↦x+1 and x↦−x on Z₁₆.",
    "why": "Rotation by 4 fixes only the pencil point, while rotation by 8 also fixes the eight diameter edges. Since a biplane automorphism fixes equally many points and blocks, the 105 factors split into one fixed factor, one orbit of length 8, and six of length 16. Each reflection fixes nine points. After subtracting the fixed factor and fixed pencil blocks, the two reflection types must fix 6 and 8 further factors. Each of the seven nonfixed rotation orbits contributes at most two to this combined count, so all seven attain two.",
    "compute": "Up to odd multipliers the fixed factor has step 1, 2 or 4. Enumerate 2-factor seeds fixed by x↦−x or x↦1−x and require exactly two common edges with every distinct rotation. Filter by diameter count: a length-16 seed meets its half-turn in two edges, so contains zero or two diameters. Counting single diameters and diameter pairs across all factors then forces two diameters in the length-8 seed and two in exactly three length-16 seeds. Assemble compatible orbits, pruning with rectangle XOR equations on the actual rows, not symmetry orbits. For any solution, lift the signs and verify all row and column sums are 16 and NNᵀ=15I+J−P on the explicit 242×242 matrix."
  }
}
