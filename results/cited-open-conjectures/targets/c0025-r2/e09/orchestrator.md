{
  "action": "deepen",
  "reason": "The Tits action gives equality, but several sporadic groups still lack a result for every maximal stabilizer. Searching by permutation character can close those gaps without assuming a class fusion.",
  "hypothesis": {
    "idea": "Test whether any maximal stabilizer in J₃, He, Ru, HN or J₄ has a coset permutation character whose zero classes have total mass below 89/325.",
    "why": "For π = Ind_H^G(1), the derangement count is exactly D = Σ_{K:π(K)=0}|K|. Even when π is unknown, ruling out every possible character of its degree with 325D < 89|G| excludes that action.",
    "compute": "Enumerate maximal stabilizers group by group, starting with J₃. Score known coset characters first. For missing ones, search nonnegative integral sums of irreducibles of degree [G:H], with trivial multiplicity one, vanishing on orders absent from H, and restricting to a permutation character on each cyclic subgroup. Impose 325D < 89|G| during the search. An infeasible search excludes the index; a feasible vector is only a lead. Verify each survivor against the actual embedding and report its complete zero-class list and exact D."
  }
}
