{
  "action": "extremes",
  "reason": "A counterexample to (1²,2⁴) above order 12 cannot be 3-edge-colorable. This gives an order-independent filter and makes an exhaustive search for the smallest failure more useful than another sample of named snarks.",
  "hypothesis": {
    "idea": "Search the complete connected simple cubic census at orders 14, 16, and 18 for a class-II graph that fails unrestricted (1²,2⁴)-colorability. Include graphs with bridges and small edge cuts.",
    "why": "Given a proper 3-edge-coloring, use two classes as ordinary matchings and contract the third matching M. The underlying simple contraction is exactly the conflict graph on M: two matching edges are at line distance two precisely when an edge joins their endpoints. It is connected with maximum degree at most four, so Brooks' theorem gives four induced colors unless it is K₅. That exception requires order 10, already covered by the reported search.",
    "compute": "Check census totals of 509, 4060, and 41301 respectively. Skip a graph only with a verified proper 3-edge-coloring; otherwise solve the full six-color instance without prescribing either ordinary matching. Check SAT witnesses against line-graph distances. For any UNSAT result, retain graph6, a deterministic CNF, and an independently checked proof. This search does not depend on the unverified order-70 cutoff."
  }
}
