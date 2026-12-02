{
  "action": "deepen",
  "reason": "Search by number of degree-three vertices rather than total order. Suppressing degree-two paths gives a smaller exact feasibility test that detects weighted obstructions even when the independence bound has slack.",
  "hypothesis": {
    "idea": "A counterexample may be a subdivision of a small 2-connected planar cubic multigraph in which the paths impose incompatible constraints on their endpoint inclusion events.",
    "why": "Thin all vertex events to probability 3/8 and use an atomless probability space. For endpoint events A and B, a path of length 1 requires P(A∩B)=0. Length 2 requires and suffices that P(A∩B)≥1/8: the middle event must fit outside A∪B. Length 3 requires and suffices that P(A∩B)≤1/4: two disjoint internal events of mass 3/8 must fit in the respective endpoint complements. Length 4 always extends: choose a middle event of mass 3/8 meeting each endpoint in at least 1/8, then apply the length-2 criterion twice. Longer paths therefore always extend too, so none occurs in a vertex-minimal counterexample.",
    "compute": "Enumerate loopless 2-connected planar cubic multigraphs in increasing order of branch count, starting with 2, 4 and 6 vertices. Assign edge lengths 1, 2 or 3 up to symmetry and retain simple triangle-free expansions. Solve an LP with one probability per subset of branch vertices, exact 3/8 marginals and the stated pair constraints; path interiors can be filled independently conditional on the branch events. For any infeasible case, output the expanded edge list and recover nonnegative integer vertex weights on that graph. Certify the strict inequality 8A<3W by exact maximum-weight independent-set enumeration."
  }
}
