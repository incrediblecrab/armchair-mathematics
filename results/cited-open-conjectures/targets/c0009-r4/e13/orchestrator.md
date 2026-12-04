{
  "action": "deepen",
  "reason": "At (10,5,40), the maximum-blue-degree-25 branch has a stronger restriction than the anchor-gap bounds: the first five and last five vertices together contain at most four internal blue edges. This gives a small search indexed by the actual linear endpoints, without choosing a blue K4.",
  "hypothesis": {
    "idea": "Search for a degree-25 avoider by fixing the two endpoint blocks and enforcing the exact peeling and degree budgets simultaneously.",
    "why": "Write s=e_B−496, so 0≤s≤4 and Σ(25−d_B)=8−2s. The eight alternating peeling rounds have 284 available slots and remove all 284−s red edges, leaving exactly s slots empty. In the four rightmost-edge rounds, the last five vertices supply 4+3+2+1 smaller-endpoint slots; only their ten internal edges can fill them. The four leftmost-edge rounds give ten disjoint slots fillable only by edges internal to the first five. Thus h internal blue edges across the two blocks force at least h empty slots, so h≤s. In particular, s=0 forces two red endpoint K5s, while s=4 forces every blue degree to equal 25.",
    "compute": "Branch on s and the endpoint blue masks up to reflection: only 6,196 mask pairs have h≤4 before symmetry. Start with h=s, where every peeling slot outside the twenty endpoint slots must be filled, then test h<s. Encode both peeling start directions, the exact degree deficit, and blue monotone-five-cycle avoidance; leave all cross-block edges free. For any SAT coloring, independently count (I,R,C) on the original linear order and return the edge list only if all three counts are zero. Keep timeouts separate from exclusions."
  }
}
