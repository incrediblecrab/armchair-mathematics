{
  "action": "deepen",
  "reason": "The cubic (1,2^7) question is settled affirmatively. Evidence favors the subcubic (1²,2⁴) conjecture, but the last family tested only one triangle parity constraint. A K₅ of heptagons gives six independent cycle constraints on the same five color swaps.",
  "hypothesis": {
    "idea": "Use the quotient consisting of a K₅ on B₀,…,B₄ and three independent vertices A₀,A₁,A₂, each adjacent to every B. Replace each vertex by a rim whose cyclically ordered ports are its incident edges, and join corresponding ports. Every choice of orders gives a simple cubic graph with 50 vertices and 75 edges.",
    "why": "In the previous all-0 join template, each heptagon uses a rotation of 4151415, up to reversal and swapping 4 with 5. Its unique port seeing both strong colors must face an A. Each B–B join then forces opposite singleton colors. Unlike the isolated triangle, overlapping triangles can impose incompatible requirements on the same swap.",
    "compute": "Vary the five B orders first. For each, try the three A-facing starts per heptagon and solve the swap equations over F₂. Prioritize orders for which every start choice fails, then vary the three A orders. Test each candidate with unrestricted six-color SAT on all 75 edges: forbid equal ordinary colors at line-graph distance 1 and equal strong colors at distances 1 or 2. Template failure is only a filter; report a counterexample only with explicit rim orders and an independently checked UNSAT proof."
  }
}
