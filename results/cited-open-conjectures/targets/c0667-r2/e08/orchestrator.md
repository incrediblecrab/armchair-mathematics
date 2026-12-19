{
  "action": "deepen",
  "reason": "Order 24 is the first unresolved order. A dedicated unrestricted census can settle it from the definitions; the subcubic and selected-hub searches cannot.",
  "hypothesis": {
    "idea": "C(5,14) minimizes the gap at order 24. Test all 39,299,897 tree classes, with no degree or symmetry restriction.",
    "why": "Deleting a centroid c gives λ₂(T) ≤ β, the largest spectral radius of a remaining branch. Since 2⁻¹² exceeds the certified gap of C(5,14), proving λ₁(T) > β + 2⁻¹² discards a tree without isolating either leading eigenvalue.",
    "compute": "Enumerate 27,940,136 unique-centroid branch multisets totaling 23 vertices with branch sizes ≤11, and 11,359,761 unordered pairs with repetition of the 4,766 rooted order-12 halves. For each tree choose a centroid c and a rational upper bound H for β; set t=H+1/4096. For branches B rooted at r, cache the exact ratios χ_(B−r)(t)/χ_B(t). If their sum exceeds t, the Schur complement certifies λ₁(T)>t. Treat every failed screen as unresolved. For survivors and all comets C(k,24−2k), 0≤k≤11, use exact inertia with multiplicities to isolate and compare gaps, resolving ties exactly if needed. If a noncomet wins, give its edge list and a rational gap upper bound strictly below every comet’s lower bound."
  }
}
