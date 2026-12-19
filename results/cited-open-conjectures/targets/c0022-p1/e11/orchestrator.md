{
  "action": "deepen",
  "reason": "The closest binary weight lists occurred at or beyond the ambient rank. At diameter equal to rank, only the cube is possible. One or two dimensions below rank, a diameter geodesic still constrains every generator. This gives a search over connection sets without assuming an automorphism group.",
  "hypothesis": {
    "idea": "Test binary Cayley graphs on F₂^(d+r) with diameter d and r=1,2 by reconstructing their generators around an isometric d-cube.",
    "why": "Choose a shortest word of length d. Every subset of its steps is shortest, since a shorter replacement would shorten the whole word. The steps therefore span an isometric coordinate cube U, and the generators in U are exactly its d unit vectors. Write T_a for the generator positions in quotient coset a, using a linear complement of U. Any two positions in T_a differ in at most two coordinates: their difference lies in U and is a sum of two generators. For r=2, any positions x,y,z from the three distinct nonzero fibers also satisfy wt(x+y+z)≤3.",
    "compute": "Enumerate r=1,2 for 5≤d≤18 up to coordinate permutations and changes of quotient lifts. Each diameter-two fiber lies in a radius-one Hamming ball or varies on at most three coordinates. Prune before BFS: for every coordinate pair i<j, the exact count 2+Σ_{a≠0}|T_a∩(T_a+e_i+e_j)| must equal the same c₂, since every e_i+e_j is at distance two. Impose constant common-neighbor counts on generators as well. For survivors, verify diameter and all intersection numbers by BFS from zero (translations cover every root), then use the realized array and isolated θ₁ to compare every eligible interior score strictly against both endpoints."
  }
}
