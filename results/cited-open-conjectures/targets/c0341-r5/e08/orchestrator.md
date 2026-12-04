{
  "action": "deepen",
  "reason": "Twelve faces is the first unresolved count at k=3. The dodecahedral core is a symmetric place to start, and convexity lets one test whole classes of length assignments without assuming degree-seven residuals are colorable.",
  "hypothesis": {
    "idea": "Every admissible nine-angulation obtained by replacing dodecahedron edges with paths, allowing length zero to identify endpoints, has fractional chromatic number at most 7/3.",
    "why": "Fix the parity of every length. A random subset of branch vertices must include each vertex with probability 3/7. On an even path of length L, require endpoint membership to differ with probability at most L/7; on an odd path, require it to agree with probability at most L/7. For integral lengths these are exact extension conditions: clearing denominators gives endpoint color sets, and each path interior extends independently. The constraints are linear, so feasible length vectors of fixed parity form a convex set.",
    "compute": "On the dual icosahedron, enumerate parity patterns p up to symmetry. Write L=p+2x with x≥0, impose degree nine everywhere and cut length at least nine on every three- or five-vertex shore; complements cover the remaining nontrivial odd shores. Initially allow real x. Test polytope vertices using exact subset marginals on bags of a tree decomposition of the dodecahedron. If all vertices pass, certify the entire cell by convexity. If a failed vertex has nonintegral x_e, split at its floor and ceiling, retaining all integer candidates. For an integral failure, construct the simple expansion, verify planarity and odd girth, and extract integer vertex weights with total W and exact maximum independent weight A satisfying 3W>7A."
  }
}
