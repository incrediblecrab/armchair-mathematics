{
  "action": "deepen",
  "reason": "The remaining sporadic maximal stabilizers form a finite search. The order sieve overlooks a useful constraint: if a stabilizer meets the class of g, it also contains every generator of the same cyclic subgroup. This can rule out apparent near misses without resolving the full class fusion.",
  "hypothesis": {
    "idea": "Every remaining sporadic action either clears 89/325 by a cyclic-subgroup sieve or reduces to a specific maximal embedding requiring exact fusion.",
    "why": "For a cyclic subgroup C of order d, the generators of all its G-conjugates contribute exactly φ(d)/|N_G(C)| to the group proportion. Each H-class of cyclic subgroups can cover only one G-class, and its normalizer order must divide the ambient normalizer order.",
    "compute": "For each untested maximal embedding H<G, use its documented fusion if available. Otherwise, for each order d, match H-classes of cyclic subgroups to compatible G-classes, maximizing the total ambient weight covered. The sum of these maxima is an upper bound U on the fixed-point proportion. Exclude the action if 1−U ≥ 89/325. For survivors, resolve the actual embedding by fusion or its coset character, list the missed classes and their sizes, and test 325D < 89|G|. Keep embeddings with missing data explicitly unresolved."
  }
}
