{
  "action": "deepen",
  "reason": "At q=8, three parameter values cover every way to add one projected point on the line through a cube edge. The 8-sum reserve screen remains exact, and every projected 8-sum can be found by checking a single edge-parallel line.",
  "hypothesis": {
    "idea": "In G=C₈³⊕C₂², test whether 47 terms supported over {0,1}³∪{(a,0,0)} can avoid a 24-term zero sum. Require the added point to occur. Test a=2,3,4; the reflection x↦1−x covers a=7,6,5 respectively.",
    "why": "D(G)=24 and K=3, so a 47-term avoider refutes the conjecture. By the reserve screen, an avoider must also have no 8-sum. In any projected 8-sum the Boolean y and z coordinates must each be constant. Off the added point’s line, x must then be constant too. On its line, the only projection tests are c₀+c₁+cₐ=8 and c₁+a·cₐ≡0 mod 8.",
    "compute": "Search tag multiplicities with total 47, using the proved same-tag pair compression. Forbid local 8-selections satisfying the projection tests and tag XOR zero. For each surviving assignment, use exact subset DP to find a tagged 24-sum; if one exists with multiplicity vector w, discard every assignment containing w componentwise. For any claimed avoider, publish its multiplicities and independently recompute the indexed coefficient [z²⁴X⁰]∏g(1+zXᵍ)ᵐᵍ."
  }
}
