{
  "action": "deepen",
  "reason": "At s=15, rotation alone forces the diameter pattern of all six length-16 factor orbits. This narrows the next search without assuming reflection symmetry or rotation-invariant signs.",
  "hypothesis": {
    "idea": "A signable (121,16,2) biplane admits a 16-cycle on the pencil blocks, with no reflection required.",
    "why": "Each full-orbit seed meets its half-turn translate in two edges. Every diameter contributes one to this intersection, while nondiameter edges contribute in pairs, so each seed has zero or two diameters. The incidence total forces three seeds of each kind. Label the diameters by Z/8. The length-8 orbit already covers every distance-4 diameter pair twice. Each other pair distance (1, 2, 3) must therefore occur in exactly one two-diameter seed: its 16 translates cover all eight pairs of that distance twice.",
    "compute": "Enumerate normalized length-8 seeds without the reflection constraint. Before generating full-orbit seeds, enumerate their seven nondiameter step counts c_i. With r_i the diameter count, summing intersections over all 16 shifts gives c_i·c_j + 2r_i r_j = 32 + 14δ_ij. Enforce these profiles and the assigned diameter distances when generating 2-factors, then test exact intersections at each shift. Impose rectangle XOR equations incrementally with independent signs for each translate. For any completion, lift to the 242×242 incidence matrix and verify both sets of sums are 16 and NNᵀ=15I+J−P for a fixed-point-free involution P."
  }
}
