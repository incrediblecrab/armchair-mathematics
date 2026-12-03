{
  "action": "deepen",
  "reason": "The missing subgroup fusions need not block the unresolved sporadic actions. A class matching tests which classes a stabilizer might meet; a permutation character also constrains all those choices simultaneously. Start with the lowest known permutation ranks, where the character search is smallest.",
  "hypothesis": {
    "idea": "For each unresolved maximal stabilizer H with known index, test whether any candidate for the coset character admits a strict violation.",
    "why": "The coset character π has degree [G:H], contains the trivial character exactly once, and has nonnegative integral values. If the permutation rank is three, π must be 1 plus two distinct nontrivial irreducibles, so even the degree equation can leave very few candidates.",
    "compute": "Enumerate nonnegative integral constituent multiplicities, equal on Galois orbits. Enforce the rank when known, π(g)=0 for orders absent from H, and |H|π(g)/|C_G(g)| integral on every class. For each k dividing the order of g, require Σ_{d|k} μ(k/d)π(g^d) to be a nonnegative multiple of k: it counts points of exact period k. Compute D by summing the sizes of the zero classes. If no candidate has 325D<89|G|, the action is excluded. If one does, verify its zero set against the actual coset action or a certified fusion before reporting it."
  }
}
