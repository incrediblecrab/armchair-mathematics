{
  "action": "deepen",
  "reason": "Deleting two adjacent vertices from Petersen leaves a four-port core with a known incompatible cap: the deleted edge and its endpoints. Earlier searches attached this core to Petersen-derived hosts. Testing unrelated caps asks directly whether any larger graph preserves the incompatibility.",
  "hypothesis": {
    "idea": "Some connected four-port cap obtained by cutting two vertex-disjoint edges of a simple cubic graph is incompatible with Petersen minus two adjacent vertices under at least one port matching.",
    "why": "The obstruction requires ruling out every colouring of one fixed eight-vertex core. Its colourings can be tabulated once, and the number that survive a join measures how close a cap comes to reproducing the Petersen obstruction.",
    "compute": "First recover zero surviving core colourings when the original two vertices are restored. Then enumerate connected caps from all two-disjoint-edge cuts of cubic bases through order 14, extending to 16 if feasible. Test all port bijections up to symmetry using exact boundary colour-distance profiles. Core ports are pairwise nonadjacent, but cap ports need not be: reject a core colouring if two B ports are matched to adjacent cap ports, since the join puts them at distance three. Record the minimum surviving core-colouring count and an explicit minimizer. For any zero, output the joined edge list and independently certify it in the intact graph by exhibiting a residual odd cycle for every eligible B and every maximal eligible A disjoint from B."
  }
}
