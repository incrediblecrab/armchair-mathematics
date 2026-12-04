{
  "action": "deepen",
  "reason": "Glue copies of H along a full facial 13-cycle. Unlike a tripod, a second copy constrains all 13 boundary vertices at once. At the target ratio, an independent set drawn from a fractional coloring meets the seam in 65/11 vertices on average, just 1/11 below the maximum of 6.",
  "hypothesis": {
    "idea": "Two copies of H, glued along suitably chosen faces with a dihedral twist, may require incompatible fractional colorings of the seam.",
    "why": "Every twist preserves planarity and odd girth. A path between distinct seam vertices is at least as long as the seam arc of the same parity: appending the other arc gives an odd closed walk of length at least 13. Thus a crossing walk cannot shorten the odd girth. Each double has 123 vertices, so an exact independence number at most 55 would already certify a counterexample.",
    "compute": "First test whether one distribution on independent sets of H, with vertex marginals 5/11, induces the same dihedrally invariant distribution on the 521 independent masks of every face. If so, conditioning on the shared mask colors every tree of such gluings at 11/5. Otherwise test all inequivalent face pairs and twists: compute the independence number by conditioning on the seam mask, then test exact fractional seam feasibility even if the unit-weight test fails. For an infeasible double, report the faces and twist, verify odd girth by parity BFS, and extract integer weights with exact maximum independent-set weight A satisfying 5W>11A."
  }
}
