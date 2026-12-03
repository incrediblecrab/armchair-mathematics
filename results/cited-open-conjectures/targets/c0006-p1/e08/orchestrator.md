{
  "action": "team",
  "reason": "Two small targets admit exact pruning without fixing any edges from an old witness. A third search can test whether unequal Wagner type sizes succeed where equal-size paired orders failed.",
  "hypothesis": {
    "idea": "Test unrestricted colourings at (4,8) on 25 vertices, balanced pentagon orders at (3,13) on 30, and fully supported weighted Wagner orders at (3,13) on 30.",
    "why": "At (4,8), a degree-14 vertex occurs among the first nine ranks. Its cyclically scanned red neighbourhood splits into two blue 7-cliques A,B, with every red edge directed from an earlier A to a later B. Since the neighbourhood has independence number at most 7 in red, König's theorem forces a red perfect matching; consequently every scan prefix has at least as many A's as B's. At (3,13), pentagon multiplicities are forced to be six each, but this does not force equal multiplicities on the Wagner graph.",
    "compute": "1. Branch on the first degree-14 rank, enforcing the matching and prefix constraints. For every pair u,v, require its common red neighbours to lie on just one of the two circular arcs between u and v: one on each arc is exactly a red MC4. 2. For the pentagon, generate the AP13-free projections on each three-type blue path with six copies per type. Merge the five projection tries, then check every surviving full word. 3. Enumerate positive Wagner multiplicities summing to 30 up to symmetry; discard profiles with fewer than 171 red edges or an independent type set of weight above 12. Search surviving orders without pairing copies. For any hit, return the mask or type word and independently count both forbidden graphs over all relevant subsets. A negative restricted search excludes only its family."
  }
}
