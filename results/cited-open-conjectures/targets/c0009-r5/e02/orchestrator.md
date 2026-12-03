{
  "action": "deepen",
  "reason": "At (a,b)=(9,4), the conjectured threshold is 28. The explicit 27-vertex witness is one vertex short, and all 28 insertion gaps can be tested exactly without imposing symmetry.",
  "hypothesis": {
    "idea": "A 28-vertex avoiding coloring extends the given witness, possibly after recoloring a few old edges.",
    "why": "With the old edges fixed, each forbidden copy containing the new vertex uses only one or two new edges. Blocking every such copy is therefore an exact 2-SAT problem for each gap.",
    "compute": "Parse the 351 witness bits and check the reported counts. For each gap, let x_i mean the new edge to old vertex i is blue. Enumerate both alternating path orientations and the monotone cycle containing the new vertex. Whenever all required old edges are red for a path, require at least one incident pattern edge to be blue; whenever they are blue for a cycle, require at least one incident pattern edge to be red. Solve all 28 instances. If all are UNSAT, release the edges incident to one old vertex at a time and retry with general SAT; the initial UNSAT results exclude only direct extensions. For any solution, output its 378 bits and independently count red paths in each orientation over all 9-subsets and blue monotone cycles over all 4-subsets. Three zero counts certify R_ref(P_9^alt,C_4^mon) ≥ 29."
  }
}
