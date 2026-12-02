{
  "action": "team",
  "reason": "The case k=1 follows from Grötzsch’s theorem. Start at k=2, but also test families across k. Failure of a (5:2)-coloring alone is not a counterexample: the fractional bound needs a strict lower certificate.",
  "hypothesis": {
    "idea": "Test three routes in parallel: enumerate small 2-connected planar graphs of odd girth 7 without excluding 4-cycles; test nonuniform subdivisions of K4 and the octahedral graph across odd girths; and glue planar two-terminal gadgets in parallel along nonadjacent terminals on a common face.",
    "why": "Enumeration targets the first unresolved candidate. Subdivisions test whether several short odd cycles together force a fractional gap. Glued gadgets can be screened for incompatible ranges of terminal color overlap, even when each gadget separately meets the bound.",
    "compute": "For each nonbipartite candidate, verify planarity and compute its odd girth g. Test k=(g-3)/2, the strongest applicable bound. Use the fractional-coloring dual to find nonnegative integer vertex weights w, then compute the maximum independent-set weight M exactly. Report a counterexample only with an explicit graph, embedding, odd-girth check, and strict inequality k·sum(w) > (2k+1)·M."
  }
}
