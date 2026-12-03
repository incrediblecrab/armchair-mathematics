{
  "action": "deepen",
  "reason": "At (4,9), the last certificate rules out preserving all 276 parent edges. It does not rule out changing even one of them. The 28-vertex seed with only 12 blue violations gives a concrete placement to test first.",
  "hypothesis": {
    "idea": "An avoiding colouring on 28 vertices contains an ordered copy of the 24-vertex parent with a small number of edge colours reversed.",
    "why": "One old-edge reversal can destroy several of the 12 blue AP₉ copies. Leaving all 102 edges incident to the four inserted vertices free allows repairs to any red MC₄ copies that reversal creates.",
    "compute": "Start with the placement that doubled classes 1,8,9,14. Put a cardinality bound on old-edge reversals only; test bounds 1, 2, 4 and 8 incrementally. Learn forbidden-copy clauses from actual red MC₄ or blue AP₉ witnesses. If this placement fails, test the smallest bounds with the ordered parent placement variable. For any solution, output the 28 hexadecimal rows and independently count both patterns over all 20,475 four-sets and 6,906,900 nine-sets. Treat bounded UNSAT only as an edit-distance lower bound for the placements tested."
  }
}
