{
  "action": "deepen",
  "reason": "Evidence favors the unresolved (1²,2⁴) conjecture. The earlier six-port construction allowed all joins to use ordinary colors. The family below forces a strong join at every host copy, for every twist. The cubic (1,2⁷) question is already settled affirmatively.",
  "hypothesis": {
    "idea": "Some twist of this 300-vertex cubic family may fail (1²,2⁴). Replace each Petersen vertex by three independent copies. For each Petersen edge insert a fresh flower snark J₅ minus a₀,a₂. Here J₅ has edges aᵢbᵢ, aᵢcᵢ, aᵢdᵢ, bᵢbᵢ₊₁, cᵢdᵢ₊₁, dᵢcᵢ₊₁ modulo 5. Join each deleted vertex’s three former neighbors bijectively to the three copies of the corresponding Petersen endpoint.",
    "why": "Every twist is a snark obstruction to ordinary 3-edge-coloring: in a putative coloring by the nonzero elements of Z₂², the two join triples of each fragment have equal sum. A zero sum would extend the coloring to J₅. The nonzero sums would therefore give a 3-edge-coloring of Petersen. This does not rule out a packing coloring, but it excludes the easy cases without sampling.",
    "compute": "Fix one triple bijection per Petersen vertex by relabeling its copies, leaving 36 local twists per vertex. Test an uncovered layout by unrestricted packing SAT. After each coloring, freeze colors on labeled fragment edges and joins; test all 36 twists at each vertex and discard their compatible Cartesian product. This is exact for the frozen coloring: no join touches two host vertices, so a line-graph path of length at most two cannot use new adjacencies at two different hosts. A full cover excludes the family. For UNSAT, publish the ten twists, explicit graph, and checked proof for the unrestricted CNF."
  }
}
