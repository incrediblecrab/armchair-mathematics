{
  "action": "deepen",
  "reason": "Test six disjoint pentagons: every colouring must place C or D on each one, regardless of the wiring. Two explicit wirings let us compare a graph where every pentagon meets every other with one that retains three tightly coupled Petersen-like pairs.",
  "hypothesis": {
    "idea": "Some pentagon expansion of K6, or of K3,3 with each edge of a fixed perfect matching replaced by three parallel edges, is not (1,1,2,3)-packing colourable.",
    "why": "In the second family, each matched pair consists of two pentagons joined by three spokes, potentially retaining the constraints of Petersen with two spokes removed. Each pair has four external ports, so the earlier two-port ring and three-port splice tests do not settle whether all three pairs can be coloured together.",
    "compute": "Replace each quotient vertex by a 5-cycle on its five edge incidences and join the two incidences of each quotient edge. Treat parallel edges as distinct. There are exactly 12 undirected cyclic orders per vertex, hence 12^6 = 2,985,984 assignments per quotient before symmetry reduction. Exhaust both families up to quotient automorphisms. On each resulting simple 30-vertex graph, compute distances and solve the exact four-colour conflict CNF. Check SAT witnesses directly; for an UNSAT hit retain the six cyclic orders, edge list, and an independently checked refutation."
  }
}
