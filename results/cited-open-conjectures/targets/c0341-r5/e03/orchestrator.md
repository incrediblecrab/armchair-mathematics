{
  "action": "deepen",
  "reason": "The earlier subdivision search used odd replacement lengths and an independence bound that can miss weighted obstructions. An exact coloring LP on the branch vertices tests mixed-parity subdivisions without adding a variable for each internal vertex.",
  "hypothesis": {
    "idea": "A planar core with short even paths and short odd paths may impose incompatible overlap requirements on its branch colors. Test k=2,3 on the triangular prism, octahedron, and cube first.",
    "why": "In a rational palette of measure 2k+1, give each branch vertex a set of measure k. If two endpoint sets overlap in measure c, a path of length 2s extends exactly when k−c≤s; a path of length 2s+1 extends exactly when c≤s. Two edges can replace up to one unit of color, and subdivided paths have disjoint interiors, so these conditions are jointly sufficient as well as necessary.",
    "compute": "For each core and edge-parity pattern up to automorphism, enumerate coordinatewise minimal positive lengths making every odd-total-length core cycle at least 2k+3. Longer lengths of the same parity only relax the coloring constraints. Use nonnegative rational masses x_S for branch-vertex subsets S, with total 2k+1, each vertex marginal k, and each edge overlap given by its pair marginal. Test the path inequalities exactly. For any infeasible instance, expand the graph and extract integer vertex weights of total W; report the edge lengths, exact odd girth, and exact maximum independent-set weight A with kW>(2k+1)A."
  }
}
