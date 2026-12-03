{
  "action": "deepen",
  "reason": "The order-10 example with 28 of 35 arcs critical gives a concrete test at higher k: can unequal vertex multiplicities make its seven dispensable arcs critical without creating a (k,k) vertex? This family can be decided for all k and multiplicities at once.",
  "hypothesis": {
    "idea": "Use the template with row masks (50,81,137,517,14,323,294,780,664,240). Replace each vertex i by w_i≥1 interchangeable vertices, either independent or forming a bidirected clique. Replace each template arc by all arcs from its tail class to its head class.",
    "why": "For an ordered pair u,v, split the two endpoints into singleton classes. Even after deleting u→v, a minimum u-to-v separator can be chosen as a union of whole remaining classes: one surviving member suffices to realize any quotient path through its class. Thus every candidate separator cost is linear in the multiplicities.",
    "compute": "Encode k≥3 and sum(w_i)≥k+1 in integer SMT. For each realized nonadjacent ordered-pair type, require every quotient u-to-v separator to cost at least k. For each arc type, remove its representative arc and require some separator to cost at most k−1. Include pairs within a class when w_i≥2, subtract distinguished endpoints from class weights, and forbid degree pair (k,k) in every class. For SAT, expand the model and independently certify strength and a private cut for every arc. UNSAT excludes this template at every k≥3, not the general conjecture."
  }
}
