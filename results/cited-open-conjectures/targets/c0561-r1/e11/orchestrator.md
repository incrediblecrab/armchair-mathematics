{
  "action": "deepen",
  "reason": "Every counterexample at (17,7) must violate a specific inequality on 16 points, regardless of the pending d=6 certificate. This gives a way to screen one section before searching for its partner, without assuming complement closure.",
  "hypothesis": {
    "idea": "Test whether every 16-point Sperner family G of VC-dimension at most 7 satisfies Δ(G)=10(|G|−8008)−3h₇(G)≤0, where h₇ counts shattered seven-sets. The full 6- and 7-layers both attain equality.",
    "why": "Split F at any coordinate into sections L and U, erasing that coordinate. No seven-set can be shattered in both sections, since adjoining the split coordinate would give a shattered eight-set. Thus h₇(L)+h₇(U)≤11440 and Δ(L)+Δ(U)=10(|F|−19448)+3(11440−h₇(L)−h₇(U)). A counterexample therefore needs a positive-Δ section at every coordinate; a universal Δ≤0 proof would settle (17,7).",
    "compute": "On the 16 points of F₁₆, maximize Δ exactly over orbit unions under x↦ax+b, first with all nonzero multipliers, then with multiplier subgroups of orders 5, 3 and 1. Compute shattering by unions of exact trace masks. A maximum of zero excludes that symmetry class. If positive, search jointly over all positive-Δ sections L and partners U, not just a maximizer; the positive section can be placed at the bottom by complementing F. Require no l⊆u, no commonly shattered seven-set, and no eight-set shattered by L∪U. Accept only |L|+|U|≥19449, then expand the orbits and verify the resulting 17-point family directly."
  }
}
