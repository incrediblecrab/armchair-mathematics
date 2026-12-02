{
  "action": "deepen",
  "reason": "Test (5,5,5,9) next. Four odd cycles can each contribute ±1, so a coloring with one monochromatic edge per cycle misses the target only when all four signs agree. This gives a cheap exact filter before unrestricted verification.",
  "hypothesis": {
    "idea": "A perfect matching on disjoint cycles of lengths 5,5,5,9 might force all four signs to agree and also block every near-balanced coloring with additional monochromatic cycle edges.",
    "why": "There are only 5³·9 = 1,125 choices of one monochromatic edge per cycle. For each choice, seven nonconstant sign patterns remain up to global reversal; all give D = 0 or ±2. A matching must invalidate every one to have any chance of being a counterexample.",
    "compute": "Use Boolean edge variables for a perfect matching, forbidding cycle edges. For each of the 7,875 witnesses, require the matching to contain an equal-color pair with at least one endpoint on a monochromatic cycle edge: this is exactly what invalidates that witness. For each surviving matching, test unrestricted colorings with 11–13 black vertices, forbidding every monochromatic neighbor–vertex–neighbor triple. If a coloring exists, add its matching-blocking clause and repeat. If none exists, retain the edge list, check simplicity and degree three, and independently enumerate all black sets of sizes 11 and 12 (complements cover 13) for an exact failure certificate. If the matching constraints become unsatisfiable, report only that this family is excluded."
  }
}
