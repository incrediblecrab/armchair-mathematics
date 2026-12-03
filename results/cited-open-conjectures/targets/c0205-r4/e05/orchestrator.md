{
  "action": "deepen",
  "reason": "Order 12 is the first unresolved order for k=3. Only 11 degree profiles remain, and at order 11 most heavy forests were excluded by testing one arc at a time.",
  "hypothesis": {
    "idea": "Test whether any of the 11 profiles at (k,n)=(3,12) admits a strong completion in which every heavy arc is critical.",
    "why": "A heavy arc u→v needs a cut (X,S,Y) with |S|=2 where it alone goes from X to Y. Both sides have size at least two because u has outdegree at least four and v has indegree at least four. For each s in S, there must also be an arc from X\\{u} to s and one from s to Y\\{v}: delete the other separator vertex together with u or v, respectively. These necessary conditions can prune cut domains before testing joint feasibility.",
    "compute": "Enumerate all part-preserving heavy-forest orbits in the 11 profiles, including isolates and distinguishing the two copies of R when present. Reject a forest if any heavy arc lacks a degree-compatible cut satisfying the separator conditions. For survivors, use direct cut SAT with shared arc variables and no assumption that the light arcs form a matching. For a solution, output labeled adjacency, all degree pairs, strong-connectivity checks for all 79 deletions of at most two vertices, and a sole-crossing cut for every arc. For an exclusion, retain orbit totals and checkable infeasibility certificates."
  }
}
