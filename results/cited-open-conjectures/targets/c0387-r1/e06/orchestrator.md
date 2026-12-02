{
  "action": "deepen",
  "reason": "Search cyclically layered difference-constraint polytopes. Both hypotheses hold by construction, so a single negative coefficient would settle the question without a separate lifting search. Nonplanar, asymmetric layer graphs go beyond the planar face-height examples already tested.",
  "hypothesis": {
    "idea": "Take a strongly connected digraph on n vertices in r cyclic layers, with arcs only from layer i to i+1 modulo r. Fix x_root=0 in layer 0. Define P by x_v−x_u≤b_uv on each arc u→v, where b_uv=1 on wraparound arcs and 0 otherwise. Test independently chosen arc sets between successive layers rather than repeated transfer words.",
    "why": "Set m_v=−i on layer i. Then rP−m has inequalities x_v−x_u≤1. Strong connectivity gives boundedness, zero is interior, and the polar is the convex hull of integral arc normals. Both polytopes are unions of standard type-A alcoves, whose regular unimodular flag triangulation restricts to each as an induced subcomplex. Thus P has index r and h* degree s=n−r.",
    "compute": "Start with r=2,3,4 and unequal layer sizes between 2 and 5, prioritizing nonplanar graphs with no cut vertex. Count L(k) exactly for 0≤k≤floor(s/2) by integer variable elimination; shortest directed paths to and from the root with weights k b_uv bound each coordinate. Recover every gamma coefficient by the stated recurrence and palindromicity. For any negative entry, retain the arc list and independently enumerate the responsible L(k) values."
  }
}
