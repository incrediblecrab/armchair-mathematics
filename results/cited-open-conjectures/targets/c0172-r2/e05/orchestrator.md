{
  "action": "deepen",
  "reason": "The missing 1,555-sector tables block direct verification of the earlier near misses. Pentagonal sleeves give a reproducible alternative: two annuli and a hub already have 16 core vertices, beyond the exhaustive order-14 result.",
  "hypothesis": {
    "idea": "Two partially guarded pentagonal annuli, one with four fan triangles at a single vertex, may impose incompatible requirements on their shared ring.",
    "why": "The shifted 00023/00104 case passed once unmarked faces were allowed to repeat colors. That rules out one shape pair, but its covering colorings can also be tested against other shapes rather than restarting for each pair.",
    "compute": "Cap the inner pentagon with a hub. Search jointly over both admissible sleeve shapes, relative shifts, and arbitrary bounded-face markings, starting with pairs containing an entry 4. For each proposed graph, solve the unrestricted open-neighborhood coloring clauses. From each witness retain its core coloring and exclude exactly the shape–marking choices it certifies: every marked face is rainbow and every vertex deficient on that choice's bare core touches a marked face. If the search exhausts all pairs, move to three annuli. For any apparent failure, output the face list and markings and independently check an UNSAT proof on the expanded graph with no port precoloring or edge inequalities."
  }
}
