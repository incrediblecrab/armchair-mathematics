{
  "action": "deepen",
  "reason": "The last round ruled out individual actions but left gaps where subgroup fusions are unknown. A class-matching bound can exclude many of those actions without guessing a fusion.",
  "hypothesis": {
    "idea": "An untested maximal stabilizer of a small-field exceptional simple group meets classes of total mass greater than 236/325. Start with every maximal stabilizer of ³D₄(2), then cover G₂(3) and the remaining F₄(2) stabilizers.",
    "why": "The Tits equality makes small-field exceptional actions worth testing. Absent-order mass alone misses a useful constraint: one stabilizer class cannot cover two parent classes, even when both have the right order.",
    "compute": "For each actual maximal inclusion H<G with a verified fusion, sum 1/|C_G(g)| over parent classes outside its image to get δ exactly. Without a fusion, join each H-class h to every G-class g of the same element order with |C_H(h)| dividing |C_G(g)|. Give the edge weight 1/|C_G(g)|. Maximum matching weight bounds the covered mass from above: each genuinely covered G-class has a distinct H-class witness. Exclude the action if this upper bound is at most 236/325; otherwise resolve it using an actual fusion or coset permutation character. For any strict violation, report G, H, the missing classes, and the exact negative integer 325D−89|G|. Use the Tits line action as a zero control."
  }
}
