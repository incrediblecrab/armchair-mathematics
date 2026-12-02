{
  "action": "deepen",
  "reason": "The unresolved (k,n,h)=(3,14,12) branch has exactly three interface types up to relabeling and reversal. This makes it possible to test the whole branch without assuming the digraph is self-converse.",
  "hypothesis": {
    "idea": "Test whether any of the three degree-three interfaces admits a completion in which all 12 heavy arcs are critical.",
    "why": "Orient the interface so its degree-three vertex a lies in X. The other two X→Y arcs have distinct tails and distinct heads because the interface contains a three-matching. Its type is therefore determined by how many of those two heads lie in N⁺(a): 0, 1, or 2. Also, a has no X-successor, and every high degree is exactly four.",
    "compute": "For each interface, enumerate heavy-forest orbits under its stabilizer, retaining both component splits 8+6 and 7+7. For each heavy arc enumerate candidate sole-crossing cuts (L,S,R) with |S|=2. Select one cut per arc jointly: each cut forbids all internal L→R arcs, so prune whenever either the X→X or Y→Y matrix cannot meet its prescribed row and column sums by bipartite flow. Search surviving completions for connectivity. A positive certificate must give the adjacency, strong connectivity after all 106 deletion sets, and a cut for each heavy arc; every other arc is critical by degree. For an exclusion, retain replayable orbit coverage and refutations."
  }
}
