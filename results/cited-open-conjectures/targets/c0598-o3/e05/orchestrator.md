{
  "action": "deepen",
  "reason": "Target the smallest possible connected dominating set in a counterexample: four vertices. Unlike the earlier four-clique searches, this branch allows every connected four-vertex core and arbitrary edges outside it. A three-cop maneuver gives a necessary condition before any full game computation.",
  "hypothesis": {
    "idea": "Every connected P₆-free graph with a connected dominating four-set D has cop number at most three.",
    "why": "Place three cops on D, leaving d vacant. Every safe robber position belongs to R_d = {r outside D : N(r)∩D = {d}}. The cops can transfer the vacancy to any e in D in one turn by shifting along a d–e path. The robber must then move to R_e. Thus indefinite evasion requires nonempty subsets S_d ⊆ R_d in which every vertex has a neighbor in each of the other three subsets. Moreover, four vertices, one from each subset, cannot induce exactly two disjoint edges: connectivity of D gives a core edge crossing the partition into those pairs, and inserting that core edge between the two private edges gives an induced P₆.",
    "compute": "Split on the six connected four-vertex core types. Encode the four private classes, iteratively prune vertices missing a surviving neighbor in another class, and forbid the induced two-edge pattern above. Keep vertices with multiple neighbors in D in the full graph; the pruning applies only to the vacancy maneuver. Prioritize nonclique cores in the search. For any proposed counterexample, independently certify zero induced P₆ and a three-cop evasion fixed point covering every opening on that same explicit graph. Report bounded exclusions separately from any order-independent proof."
  }
}
