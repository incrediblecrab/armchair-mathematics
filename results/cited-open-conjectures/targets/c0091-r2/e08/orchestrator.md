{
  "action": "deepen",
  "reason": "Search across three-edge cuts. The two-port closure and four-edge join results do not settle this case, and three ports have only 74 boundary equality types at four colours and 87 unrestricted. That makes it practical to test both direct joins and assemblies of unbounded order without enumerating their graphs individually.",
  "hypothesis": {
    "idea": "Two three-port pieces may admit compatible unrestricted colourings but no compatible four-colourings. If no seed pair does, build new pieces by joining three old ones in a triangle, leaving one port exposed on each.",
    "why": "Every connected cubic shore with three distinct degree-two ports is obtained by deleting a vertex from a cubic graph. The existing census therefore supplies exhaustive seeds. Triangle composition tests simultaneous compatibility around a cycle, which pairwise matching alone cannot establish.",
    "compute": "Delete vertex-orbit representatives from cubic parents through order 18, retaining connected shores. Record the three ordered (port colour, missing-neighbour colour) pairs. Compute four-colour relations first and test direct joins under all six port bijections, reversing each pair. For every disjoint match, test unrestricted feasibility on its actual realizers. Then compute both relations for triangle compositions in increasing realized order, deduplicating by the relation pair up to port permutation and retaining reconstruction data. For any unrestricted-only join, output the reconstructed graph, an explicit colouring, and the two exact disjoint four-colour relations as the lower-bound certificate."
  }
}
