{
  "action": "deepen",
  "reason": "The strongest near-collision has two exact exclusions: arbitrary plane thinning with no joining points, and arbitrary joining-line size with the full plane. Neither controls their interaction. The last round proposed testing it but reported no mixed case.",
  "hypothesis": {
    "idea": "In the rank-nine family U(2,m+1) ⊕ C(N), take N proper and freely add t points on the line between marked summand points. Test a mark in ker π and a mark projecting to each inequivalent point of N.",
    "why": "For fixed marked N, the gamma quartic is affine separately in m−1 and t: a flat chain can distinguish at most one unmarked point of the uniform summand and at most one added joining point. Four small computations therefore determine the entire two-parameter family, including its mixed coefficient.",
    "compute": "Model the construction as parallel connections of C(N), U(2,t+2), and U(2,m+1) in a chain; adjacent flats must agree on membership of their shared point. Start with all spanning marked plane restrictions up to symmetry for q=2,3, then test a full line plus one off-line point and unions of two lines at larger q. Compute the four quartics at m=1,2 and t=0,1. Test the known cuts −q, −q/(q+2), −1/10 on the base, both first differences, and the mixed difference: compatible signs certify all m,t for that marked restriction. Where signs fail, use the exact discriminant to locate candidate integer parameters. Report a counterexample only after independently recomputing H* by kernel inversion and certifying a Sturm root deficit on its squarefree part."
  }
}
