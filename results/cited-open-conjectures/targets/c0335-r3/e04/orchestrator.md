{
  "action": "deepen",
  "reason": "A single-edge subdivision search covers every proposed odd-order mask and also tests placements that push an entire nonleaf subtree one level deeper. It needs only 122,199 edge choices before symmetry reduction.",
  "hypothesis": {
    "idea": "Some subdivision of a noncomplete even-order mask, or of an interior edge of a complete mask, beats the complete cubic tree of the resulting odd order.",
    "why": "The even-order ranking need not survive subdivision: subdividing an edge increases old pair distances by one precisely across its cut. Every proposed odd mask is included because suppressing its unique degree-two vertex recovers an even mask.",
    "compute": "For each of the 1,771 even mask classes S on 46+2k vertices (0≤k≤24), subdivide one representative of every edge orbit. Compare each resulting T with the consecutively filled C on 47+2k vertices, skipping isomorphic copies. Use exact coordinate-ratio bounds from powers of the distance matrices; isolate the largest characteristic roots exactly if bounds do not separate. For a strict reversal, report the mask, subdivided edge, and rational bounds U(T)<L(C)."
  }
}
