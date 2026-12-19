{
  "action": "deepen",
  "reason": "At (4,9), a 28-vertex colouring already avoids red MC₄ and has only 12 blue AP₉ copies. The failed twin search forced each added vertex to copy an entire neighbourhood. Dropping that restriction leaves just 102 free edges while preserving the certified 24-vertex parent.",
  "hypothesis": {
    "idea": "The 24-vertex parent extends to an avoiding colouring on 28 vertices by inserting four vertices with independently chosen incident edges.",
    "why": "Every forbidden copy in an extension must use a new vertex: the parent avoids red MC₄, and deleting the last vertex along a blue AP₉ would leave a blue AP₈. Thus every obstruction has a free edge on which to branch.",
    "compute": "First use the placement obtained by doubling classes 1,8,9,14. Fix only the old-old edges. Solve by SAT with lazy separation: for each red MC₄ or prescribed blue AP₉ found, add a clause requiring at least one of its free edges to change colour. If UNSAT, test the other placements among the C(28,4)=20,475 choices of new positions. For a solution, report all 28 row masks and independently enumerate all 20,475 four-sets and 6,906,900 nine-sets to certify both counts are zero. Exhaustive UNSAT would rule out only extensions of this parent, not the conjecture."
  }
}
