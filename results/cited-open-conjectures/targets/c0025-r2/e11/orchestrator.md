{
  "action": "deepen",
  "reason": "The Tits group attains equality, but the all-parameter Ree octagon line bound does not cover nonparabolic stabilizers. The first simple full Ree group, ²F₄(8), has classified maximal subgroups and maximal tori, so all its nonparabolic actions can be screened together.",
  "hypothesis": {
    "idea": "Test whether any nonparabolic maximal subgroup H of G = ²F₄(8) meets classes of total mass greater than 236/325.",
    "why": "Even when H contains elements from a torus T, it can miss most elements of T. Counting by exact element order rather than discarding the whole torus can certify many actions without computing class fusion.",
    "compute": "For each H and each G-conjugacy type of maximal torus T, count the regular elements of T whose orders do not occur in H. Divide by |N_G(T)| and sum over torus types; regular semisimple elements lie in a unique maximal torus, so there is no double counting. Discard H if the sum is at least 89/325. For every survivor, resolve which ambient classes meet that specific H, sum the sizes of all missed classes to obtain D, and test 325D < 89|G|."
  }
}
