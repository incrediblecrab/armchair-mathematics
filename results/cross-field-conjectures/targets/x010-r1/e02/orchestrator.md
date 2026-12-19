{
  "action": "swarm",
  "reason": "The three experiments tested particular designs at one moment tradeoff each. A broader search can compare entire moment frontiers: a strict gap in any positive support direction gives a counterexample to Σ after diagonal rescaling.",
  "hypothesis": {
    "idea": "Search asymmetric rational triangles and quadrilaterals for a direction t>0 in which a rational-site design beats the full dictionary on A+tB. Prioritize polygons without reflection symmetry; vary both ρ and t.",
    "why": "If a design has moments (a,b), both positive, and a+tb exceeds the dictionary maximum, apply T(u,v)=(u,√(a/b)v). T commutes with Λ and carries the dictionary exactly to the transformed dictionary, including tangencies and leaf roots. The design now scores a. Any transformed dictionary design scoring at least a would pull back to one with A≥a and B≥b, contradicting the strict support gap.",
    "compute": "Compare the full dictionary LP against an independent rational grid LP using vertices, side subdivisions and interior sites. Sweep support slopes for each polygon rather than rerunning only max-min. Refine near positive gaps, then recover exact rational primal masses and conductances. Certify the dictionary upper bound with rational vectors U_i and C<a+tb satisfying (U_i−U_j)·(x_i−x_j)≥0 and u_i²+t v_i²+U_i·Λx_i≤C at every dictionary site. Before rounding a numerical dual, add εx_i to U_i: this buys ε‖x_i−x_j‖² of strict pairwise slack, allowing verification with rational isolating intervals for the leaf roots. Report a candidate only after the exact inequalities pass."
  }
}
