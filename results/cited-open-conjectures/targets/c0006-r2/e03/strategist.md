[
  {
    "idea": "Upward at (5,7): five consecutive blue cliques on 27 vertices, with independently chosen edges between cyclically adjacent cliques.",
    "why": "A red MC₅ must use one vertex from each clique. Its existence therefore depends only on the five interfaces B₁B₂, B₂B₃, B₃B₄, B₄B₅ and B₅B₁. All other inter-clique edges can safely be made red. Unlike a distance threshold, this permits different vertices in the same clique to block different cycles.",
    "compute": "Write |Bᵢ|=6−dᵢ. The deficits sum to 3, giving just 35 ordered size vectors; retain every order because AP₇ is ordered. Batch them by deficit partition: 3, 2+1, or 1+1+1. For each vector, leave every interface edge free, forbid each all-red transversal cycle (at most 4,500), and forbid the prescribed blue zigzag on each sorted 7-set not already blocked by a fixed red edge.",
    "progress_signal": "A model gives an explicit colouring at T=27. Certify it by counting red transversal cycles and blue ordered AP₇ copies; two zeros prove R≥28. Checked UNSAT for all 35 vectors excludes this entire construction, not other colourings."
  },
  {
    "idea": "Downward at (4,8): test whether any avoiding 23-vertex prefix can accept a 24th vertex, eliminating its incident edge choices exactly.",
    "why": "Fix the leftmost blue neighbour p of vertex 24. Mark each prefix vertex b that is the smallest vertex of a blue AP₆. Every marked b>p must be red to 24: otherwise p,24 followed by that AP₆ is a blue AP₈. Conversely, this accounts for every new AP₈, since deleting its first two path vertices leaves precisely such an AP₆.",
    "compute": "Search unrestricted avoiding prefixes by SAT, with a selector for p. Set Fₚ={i:i<p}∪{marked b:b>p}; for the no-blue case take Fₚ=[23]. Colour exactly Fₚ red to 24 and everything else blue. This uses the fewest possible red edges for that p without creating a blue AP₈. The extension works iff no red increasing path a–b–c in the prefix has both a,c in Fₚ. Encode the marks from sorted 6-sets and this last test from sorted triples.",
    "progress_signal": "A checked UNSAT proof covering every p proves R≤24<25=T, a downward counterexample. A model instead gives a 24-vertex colouring that rules out downward failure at this pair."
  },
  {
    "idea": "Upward at (3,12): search all triangle-free red graphs on 28 ordered vertices through just three possible degree profiles, rather than permuting one modular graph.",
    "why": "Every red neighbourhood is a blue clique, so red degrees are at most 11. An AP₁₂-free blue graph has at most 27+26+⋯+18=225 edges: delete the leftmost blue edge into each right endpoint, discard the now-isolated first vertex, and reverse the order. A surviving AP₁₁ would extend back to an AP₁₂ using a deleted edge. Iterating gives the bound. Thus at least 153 edges are red, and the total red degree deficit from 11 is at most 2 and even.",
    "compute": "Run one 300-second SAT search per profile: all degrees 11; one degree 9 and the rest 11; or two degrees 10 and the rest 11. Leave the exceptional positions free. Forbid red triangles directly. Detect blue AP₁₂ by interval DP: start at a blue edge (i,j), then move the left and right endpoints strictly inward alternately, requiring each new edge blue. Ten moves give exactly the forbidden path.",
    "progress_signal": "One adjacency matrix with zero red triangles and zero blue ten-move chains proves R≥29>28=T. Checked UNSAT for all three profiles proves R≤28; a timeout on any remaining profile is inconclusive."
  }
]
