{
  "action": "team",
  "reason": "A missing class fusion need not block an entire maximal-subgroup search. Each distinct G-class meeting H needs a distinct H-class as a witness, which gives a stronger exclusion test than element orders alone.",
  "hypothesis": {
    "idea": "Test three disjoint sets of unexhausted maximal actions: F₄(2), ³D₄(2) and G₂(3); the sporadic groups with tabulated maximal subgroups; and the small classical groups PΩ₈⁺(2), PSU₄(3) and PSL₃(4).",
    "why": "A counterexample requires H to meet G-classes of total mass strictly greater than 236/325. Even an ambiguous embedding can be ruled out if there are too few compatible H-classes to witness that mass.",
    "compute": "Use verified class fusions first. For each unresolved pair, build a bipartite graph on H-classes and G-classes, allowing h→g only for equal element orders and |C_H(h)| dividing |C_G(g)|. Weight each edge by 1/|C_G(g)|. The exact maximum matching weight bounds the nonderangement proportion from above; discard the pair if it is at most 236/325. For survivors, resolve one embedding at a time by fusion or its coset permutation character, and sum the exact masses of the zero-fixed-point classes. A matching above the cutoff is not a counterexample."
  }
}
