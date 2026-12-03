{
  "action": "swarm",
  "reason": "Start with three complementary searches: enumerate small near-triangulations, including ones with cut vertices; test wheels and triangulated strips with long runs of degree-3 boundary vertices; and search for incompatible gadgets glued along an edge or triangle. Degree-3 vertices are promising because they force three pairwise inequalities without assuming the coloring is proper.",
  "hypothesis": {
    "idea": "Two patches may each admit valid colorings but impose incompatible conditions at a shared separator.",
    "why": "A separator has few states: record its vertex colors and, for each separator vertex, the set of colors it sees inside each patch. On gluing, take unions before testing the final degree requirement; rejecting a patch earlier could produce a false counterexample.",
    "compute": "For any gluing with no surviving state, output its plane embedding and independently count colorings by exhaustive search up to color permutation, testing only the stated neighborhood condition. An exact count of zero and triangular bounded faces certify the counterexample."
  }
}
