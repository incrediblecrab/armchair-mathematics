{
  "action": "team",
  "reason": "Test the three remaining order-14 profiles in parallel. Each has only four low-arc patterns up to relabeling: choose a matching of size three, then classify the fourth arc by which of its endpoints are already matched. This includes every repeated-endpoint case missed by a matching-only search.",
  "hypothesis": {
    "idea": "Search one profile per team: (a,b,c) = (6,8,2), (7,7,2), or (7,7,3), all with t=0 and q=4. In each, fix the low A→B support to four disjoint edges, a two-edge star centered in A or B plus two disjoint edges, or a three-edge path plus one disjoint edge.",
    "why": "For a mixed witness (U,S,W), exactly 3−|A∩S| low arcs have tails in A∩U, with distinct heads, and the remaining 3−|B∩S| have heads in B∩W, with distinct tails. At most |B∩S| of the first group's heads lie in S, so at least one low arc lies wholly in U; dually, another lies wholly in W. These are necessary filters, not prescribed shore sizes.",
    "compute": "For each fixed low support, enumerate heavy forests up to relabelings preserving that support, or encode them directly. For each heavy edge retain pure and mixed cuts crossed by that edge alone among fixed arcs. Selecting a cut forbids exactly the internal arcs (A∩U)→(A∩W) and (B∩U)→(B∩W); solve these constraints jointly for one completion with the required degrees and strong 3-connectivity. For a survivor, output adjacency, degree pairs, connectivity after every deletion of at most two vertices, and a sole-crossing cut for every arc. Distinguish exhausted cases from timeouts."
  }
}
