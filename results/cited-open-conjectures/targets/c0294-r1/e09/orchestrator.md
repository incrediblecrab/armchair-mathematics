{
  "action": "deepen",
  "reason": "At (c,r,k)=(5,10,3), lowering just one score weight from 36 to 25 puts the expected cost for the balanced neighborhood profile at 5735/144, below the obstruction threshold of 40. The only new case to certify is a 15-vertex selection with a unique vertex of semidegree 2.",
  "hypothesis": {
    "idea": "Every non-Hamiltonian three-per-class selection still has cost at least 40 with x=d⁺−6 and weights w₀,…,w₆=(0,1,4,11,25,35,34).",
    "why": "The earlier certificate covers selections with no |x|=4, and two such vertices already cost 50. Reverse all arcs if necessary so the unique exceptional vertex v has indegree 2. A violation then leaves a cost budget of only 14 for the other vertices, whose scores sum to −4.",
    "compute": "First maximize the exact hypergeometric expected cost over all sorted neighborhood profiles d₁,…,d₄ in [0,10] summing to 20; check that 15 times the maximum is below 40. Then split the obstruction search by whether v’s two in-neighbors lie in the same class or different classes. On the remaining 14 vertices encode subset-path reachability: a Hamilton cycle through v exists exactly when a spanning directed path starts at an out-neighbor of v and ends at an in-neighbor. Forbid all such paths under the cost budget and seek checked UNSAT proofs for both cases. A satisfying orientation would refute only the proposed weight certificate, not the conjecture."
  }
}
