{
  "action": "team",
  "reason": "Run an exact small-order search alongside two construction searches. Test k=2 as well as k=3: a k=2 example would refute the quoted theorem, while a k=3 example would settle the proposed analogue negatively.",
  "hypothesis": {
    "idea": "Look for essential arcs from a vertex of outdegree greater than k to a vertex of indegree greater than k. Try two ways to force their essentiality: glue blocks across separators of size k−1, or arrange overlapping tight cuts cyclically.",
    "why": "Every counterexample must contain such an arc. Otherwise the high-outdegree vertices send all their arcs into vertices of indegree k. Those receivers are themselves high-outdegree, since no vertex has both degrees k. The senders then emit more arcs than the receivers can absorb. For the required arc to be essential, it must be the unique arc across a cut with at least two vertices on each shore.",
    "compute": "In the exact-search branch, start at n=k+2 and encode all partitions V=X⊔S⊔Y with X,Y nonempty and |S|≤k−1. Require at least one arc X→Y per partition, require every selected arc to be the unique X→Y arc for some partition, and require d⁺>k or d⁻>k at every vertex. Apply the same independent cut check to both construction branches. For a hit, retain the arc list, degree pairs, minimum cut-crossing count over the partitions, and one witnessing partition per arc."
  }
}
