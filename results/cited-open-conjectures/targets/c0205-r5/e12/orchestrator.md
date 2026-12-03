{
  "action": "deepen",
  "reason": "A two-sheet lift preserves the ten-vertex template’s degrees, so no vertex can become (3,3). Unlike a blow-up, it can send an alternative path to the wrong copy of its destination. This gives a new way to make the seven dispensable arcs critical.",
  "hypothesis": {
    "idea": "Some two-sheet lift of the template with row masks (50,81,137,517,14,323,294,780,664,240) is minimally strongly 3-connected.",
    "why": "Replace each arc i→j by (i,b)→(j,b XOR s_ij) for b=0,1. The nine heavy arcs form a spanning tree, so swapping sheet labels independently at base vertices lets us fix all nine tree signs to zero without losing any lift. Only 26 binary choices remain. Every nonheavy arc is automatically critical once strong 3-connectivity holds.",
    "compute": "Use SAT to search the 26 signs. For each heavy arc’s sheet-0 copy, require a separator of at most two vertices and two shores with that copy as the sole arc from the tail shore to the head shore. Sheet exchange certifies the other copy. For each model test strong connectivity after all 211 deletion sets of size at most two. On failure, take a sink SCC as one shore and add the clause requiring a surviving arc out of it; repeat until a model passes or SAT proves exhaustion. For a passing lift, report its signs, forward and reverse spanning trees after each deletion set, and private cuts for the heavy arcs. UNSAT excludes only this lift family."
  }
}
