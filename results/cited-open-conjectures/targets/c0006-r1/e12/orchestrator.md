{
  "action": "team",
  "reason": "The triangle Ramsey–Turán bound closes (3,12,28): with red independence number at most 11, the red graph has at most 3·28²−15·28·11+20·11²=152 edges, but blue AP₁₂ avoidance requires at least 153 red edges. At (3,14,33), the same bounds leave 210–212 red edges. This gives both an explicit candidate and a tight unrestricted search.",
  "hypothesis": {
    "idea": "Test whether R(3,14) differs from 33 in either direction. The first upward candidate is an ordering of a 212-edge triangle-free graph: blow up vertices 0,…,7 of the Wagner graph (red differences ±1 or 4 modulo 8) into independent sets of sizes (6,6,6,6,6,1,1,1).",
    "why": "The five large classes induce a C₅ on their labels, and the Wagner graph has independence number 3. Thus a red-independent set has at most 6+6+1=13 vertices. A blue AP₁₄ is not forced by a clique alone; the ordering matters.",
    "compute": "Run three searches in parallel. (1) Search all interleavings of the eight classes, without assuming consecutive packets; only the class word matters. (2) Search unrestricted colourings on 33 vertices with triangle-free red, red independence number at most 13, and 210–212 red edges. There are 318 possible blue rank/endpoint slots and at least 316 blue edges, so at most two slots can be unused. (3) Search unrestricted colourings on 32 vertices: checked UNSAT there refutes the conjecture downward. For any 33-vertex witness, output the class word or edge bits and independently count red triangles and compute the exact longest blue alternating path; the required results are zero triangles and at most 13 path vertices."
  }
}
