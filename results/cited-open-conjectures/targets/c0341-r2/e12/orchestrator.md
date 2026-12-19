{
  "action": "deepen",
  "reason": "At k=2, nine-vertex 4-connected triangulations are the first unexhausted roots and cannot be split along a separating triangle. On each root, 512 linear inequalities suffice to search simultaneously for an admissible subdivision and a fractional-coloring obstruction, without enumerating every edge labeling.",
  "hypothesis": {
    "idea": "Some non-bipyramid nine-vertex 4-connected plane triangulation has a doubled-path subdivision of odd girth seven with fractional chromatic number greater than 5/2.",
    "why": "Replace each edge e by internally disjoint paths of lengths 2d_e and 7−2d_e, with d_e in {1,2,3}. Normalize the color palette to mass 5 and give each branch vertex mass 2. The exact path-extension condition on endpoint overlap p_e is p_e≥1 for d_e=1, p_e≤1 for d_e=2, and p_e=0 for d_e=3. Rational palette masses can be scaled to integer colors, so infeasibility tests fractional coloring itself, not just (5:2)-colorability.",
    "compute": "Generate the nonisomorphic roots. For each, forbid label combinations producing an expanded cycle of length 3 or 5. Jointly search the remaining labels and a rational Farkas witness: use free y_0,y_i and edge variables (c_e,t_e), imposing (c_e≤0,t_e=c_e) for label 1, (c_e≥0,t_e=c_e) for label 2, and (c_e≥0,t_e=0) for label 3. Require y_0+Σ_{i∈S}y_i+Σ_{e⊆S}c_e≥0 for every branch subset S, and 5y_0+2Σ_i y_i+Σ_e t_e≤−1. These are disjunctive linear constraints with no big-M bound. For any solution, publish the root and labels, verify odd girth, and extract integer vertex weights with 2W>5M; compute M exactly by conditioning on each branch subset and optimizing the remaining weighted paths. Exact unsatisfiability excludes the whole labeled family on that root."
  }
}
