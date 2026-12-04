{
  "action": "deepen",
  "reason": "Target complement size five for every cyclic order. A counterexample must contain a pair of holes’ coordinates that occurs together in at least three translates of D. This restricts the shape of D and reduces each family search to at most 160 candidate holes, independently of n.",
  "hypothesis": {
    "idea": "Every compatible hole family for |D|=5 has size at most 32. Search for 33 holes using a selected two-point hole {0,s} as the anchor.",
    "why": "Close the family downward and translate an active point to 0. Every active point then lies in D−D, of size at most 21, so the empty hole and singletons alone give at most 22 holes. Choose a selected pair and normalize it to {0,s}. Its witness count is r=|D∩(D+s)|; the one- and two-witness bounds force r≥3. Thus D has at most 5−r≤2 non-full runs along s, besides any full s-orbits. Every selected hole is a subhole of one of the r translates containing the pair.",
    "compute": "Enumerate those run shapes, including full orbits when ord(s)≤5. For symbolic offsets, split on equalities among forms d_i−d_j−d_k with d_i∈D: all candidate points are differences d_i−d_j, and the forms give every possible witness shift for each point. Thus each equality pattern fixes the exact compatibility graph without a cutoff on n. Merge duplicate holes and solve for a clique of size 33 containing the anchor. An upper bound may discard a whole branch; a positive result requires explicit cyclic parameters and 33 distinct holes whose pairwise unions, including self-pairs, each have a verified witness shift."
  }
}
