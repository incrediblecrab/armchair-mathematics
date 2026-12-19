{
  "action": "deepen",
  "reason": "At k=3, n=11 is the first order permitting a vertex high in both degrees. With exactly one such vertex, the counting bounds are tight enough to force a tree, making this a targeted exact search rather than another sampling run.",
  "hypothesis": {
    "idea": "Test whether a counterexample exists with five outdegree-3 vertices X, five indegree-3 vertices Y, and one vertex z high in both degrees.",
    "why": "The arcs X→Y must contain a matching of size two: otherwise deleting z and one covering vertex blocks X from Y. If l is the number of X→Y arcs, the six high-outdegree tails send at least 24−(15−l)=9+l arcs to high-indegree heads. The heavy-arc forest on twelve split copies has at most eleven edges. Thus l=2, the two arcs form a matching, the eleven heavy arcs form a spanning tree, and every high degree is exactly four. Deleting the two matching tails also forces an unmatched X vertex to send an arc to z; dually, z must send an arc to an unmatched Y vertex.",
    "compute": "Enumerate bipartite trees up to side-preserving isomorphism with six tails and six heads, maximum degree four, and distinguished nonadjacent copies of z. Do not count the identity edge between those copies as a digraph arc or require it to be critical. Solve for the two matching arcs and remaining arcs subject to simplicity and the forced degrees. Require a two-vertex separator witness for each of the eleven heavy arcs; every other arc is critical by its tail's outdegree or its head's indegree. For any hit, output the arc list and degree pairs, independently check strong connectivity for all 67 deletions of at most two vertices, and give a deletion witness for every arc. A negative result excludes only this parameter case."
  }
}
