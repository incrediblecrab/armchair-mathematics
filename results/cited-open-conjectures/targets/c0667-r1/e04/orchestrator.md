{
  "action": "deepen",
  "reason": "The unequal-radius edge search stopped at order 26. A necessary condition on each limb separately can rule out entire order splits before enumerating partners, making a systematic extension more useful than another near-match sample.",
  "hypothesis": {
    "idea": "Test whether any unequal-radius join with a sign-changing nodal edge beats every comet at orders 21–34. Start with the smaller limb, without imposing a size cutoff on its partner.",
    "why": "Let ab be the nodal edge, H the positive limb containing a, and H⁺ the tree obtained by attaching one leaf at a. Restricting the λ₂ eigenvector to H gives ρ(H)>λ₂ because the omitted neighbor has opposite sign. Also H⁺ is an induced subtree of T, so λ₁(T)≥ρ(H⁺). Thus g(T)>ρ(H⁺)−ρ(H), independently of the partner. Both limb radii also lie between λ₂(T) and λ₁(T), so their difference is a second lower bound.",
    "compute": "For each n, take a certified upper bound U on the best comet gap. Enumerate smaller rooted limbs through order floor(n/2), using P_H⁺(x)=xP_H(x)−P_{H−a}(x) to discard every root with ρ(H⁺)−ρ(H)≥U. Only for surviving order splits, search complementary limbs with distinct radii less than U apart and apply the same leaf test. Isolate the top two roots of P_HP_J−P_{H−a}P_{J−b} for survivors. Certify a win only by strict separation from every same-order comet; record which order splits are fully excluded."
  }
}
