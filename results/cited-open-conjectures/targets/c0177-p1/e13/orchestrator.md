{
  "action": "deepen",
  "reason": "Only one five-site Petersen orbit was exhausted. A colouring can rule out a whole product of fragment choices, so search for incompatible placements directly rather than enumerate layouts orbit by orbit.",
  "hypothesis": {
    "idea": "Five or more substitutions from the existing three-port library may jointly obstruct every colouring, even though no four do. Test all ten Petersen sites, pinning one site to be nonbare by symmetry.",
    "why": "The distance constraints have an exact local form: each closed neighbourhood contains at most one C, and for every edge uv, N[u]∪N[v] contains at most one D. This captures paths crossing multiple joins, including at adjacent ports and bare sites.",
    "compute": "For each ordered fragment, tabulate feasible triples of port records (own colour, guessed external neighbour colour, number of D in the port's closed neighbourhood). Enforce the local rules inside the fragment using the guessed colours. Across a join uv, match the guesses, forbid equal low colours, and require the two D counts minus [u=D]+[v=D] to be at most one (subtract both indicators). This is exact because a Petersen join edge has no common neighbour. At each site retain inclusion-minimal tables among its allowed choices. Use SAT to choose an uncovered layout; each feasible boundary assignment rules out the Cartesian product of all tables admitting it. For any infeasible layout, recover explicit edges and independently certify unrestricted full-graph UNSAT. If no layout remains, report the library exclusion, not a general proof."
  }
}
