{
  "action": "deepen",
  "reason": "No counterexample is certified. The suggested old-long-line case is impossible as stated: if two planes cover the deletion, any line with at least three old points has two in one cover plane and lies in it. The untested case is an exterior point on an old two-point cross join, possibly on several at once.",
  "hypothesis": {
    "idea": "Test whether making several cross joins concurrent can destroy real-rootedness in the dual. Prioritize realized two-plane deletions with the weakest certified margins, not corners of the incidence relaxation.",
    "why": "The cross joins through a new simple point must form a matching between the two plane-exclusive point sets. This narrows the search, and modular cuts distinguish feasible matchings from incidence patterns that cannot define a matroid.",
    "compute": "Enumerate single-point extension modular cuts C up to deletion symmetry. Require C to contain a cross join, exclude both cover planes and all old points, and enforce upward closure and closure under intersections of modular pairs. Use r(X∪{e})=r_D(X)+1[cl_D(X)∉C] to construct each extension N. Skip extensions still covered by two planes when already certified. For each remaining M=N^∨, compute Γ exactly. If a separator fails, rebuild H* by DH*=V on the actual dual flats and compare its square-free degree with its exact Sturm count on (−∞,0]. Report a counterexample only for a strict deficit, giving D, the minimal flats of C, and the polynomial."
  }
}
