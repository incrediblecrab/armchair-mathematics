{
  "action": "deepen",
  "reason": "Test the hexagonal bipyramid B₆ for all k. Its k=2 case is settled, and a cut-decomposition argument reduces every larger k to k≤17 on B₆ or a contraction. This gives a finite search for a fractional obstruction, not just a failed Kneser coloring.",
  "hypothesis": {
    "idea": "Some asymmetric doubled-path labeling of B₆ violates the fractional bound. Give edge e paths of lengths 2d_e and 2k+3−2d_e; allow d_e=0 to mean endpoint identification.",
    "why": "Put T=k+3/2. The odd-girth inequalities are exactly the cut-polytope cycle inequalities for d/T, with 0≤d_e≤T. Since B₆ is planar, d is a nonnegative combination of cuts of total mass T. Its 18 edges require at most 19 cuts by Carathéodory. For k≥18 some cut has mass at least one. Subtracting one copy preserves admissibility at k−1. Any fractional endpoint coloring there lifts by adding one unit of color on each complementary shore: every vertex gains one and the endpoint difference increases by one exactly on cut edges. Thus failure descends.",
    "compute": "Search 2≤k≤17, starting at k=3. Use 256 nonnegative masses x_S on branch-vertex subsets, totaling 2k+1 with each vertex marginal k. Exact path extension requires d_e−1≤Σ_{S:u∈S,v∉S}x_S≤d_e for each oriented edge e=uv. Search jointly for admissible integer labels and a normalized Farkas witness of infeasibility, linearizing dual products with binary digits of k and d_e. For any hit, construct the subdivided graph, check its odd girth, and extract integer vertex weights with exact maximum independent-set weight M satisfying kW>(2k+1)M."
  }
}
