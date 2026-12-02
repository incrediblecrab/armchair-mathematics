{
  "action": "deepen",
  "reason": "A counterexample with a bridge must have a lobe admitting neither +1 nor −1 imbalance with its root black: otherwise orient the two roots oppositely and their imbalances differ by at most two. This gives a stronger target than failure of the chain invariant alone.",
  "hypothesis": {
    "idea": "Search for a first failure of the invariant P = (1∈S or −1∈F) on a bridgeless core with many attachments, rather than extending two-port chains.",
    "why": "In a smallest rooted lobe failing P, every child lobe across a bridge from the root’s core satisfies P. Replace each child by the subdivided K₃,₃ gadget A (S={1}, F=∅) or the 19-vertex gadget B (S=F={−1}), according to its witness. Replacement only removes legal boundary states, so failure persists. A singleton root joining two children preserves P: with opposite-colored children, two A witnesses give −1 in F and mixed witnesses give 1 in S; for two B witnesses, make one child match the root to get 1 in S.",
    "compute": "Enumerate bridgeless simple cores of degrees two and three, with a distinguished degree-two root and an A/B choice at every other degree-two vertex. For each legal core coloring with black root, start with its imbalance, subtract the vertex sign at each A site and add it at each B site. At any subset of B sites having no same-color core neighbor, subtract twice the site sign; these are exactly the legal monochromatic attachment edges. Record S and F, prioritizing S={−1}, F=∅: three copies at a center would have exact spectrum {−4,4}. Test other failing signatures by the full center formula, and independently certify any hit on the expanded graph."
  }
}
