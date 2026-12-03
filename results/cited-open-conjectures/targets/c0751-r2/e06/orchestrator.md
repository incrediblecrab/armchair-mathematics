{
  "action": "deepen",
  "reason": "The 5×5 search never reached height solving. The known all-even planar grid templates do pass that first test, but their rank certificates assume every parallel chord stays parallel. Search these templates without that assumption.",
  "hypothesis": {
    "idea": "A grid template from §6.2 may admit a spatial counterexample when parallel classes split or a site carries multiple heights. Start with S₈, then S₁₀, S₁₄, S₁₆, S₁₈. For each, test singleton fibers and the smallest even enlargement: one triple fiber or two double fibers.",
    "why": "With planar coordinates fixed, every determinant of three spatial differences is linear in the unknown heights. An odd count at a generic height therefore gives a finite set of exact linear branches that covers every possible repair, without bounding the heights.",
    "compute": "Pin three heights over noncollinear sites to zero by an affine shear. On each remaining height subspace, apply the full spatial certificate symbolically at generic heights. For an odd line count along a secant d, use a normal d×e with e a generic fixed rational vector; for an odd cross-product count use its two defining secants. Branch on det(d,e,p−q)=0 for pairs with generically distinct projected values, deduplicating kernels. Every repair must merge two such values or make the normal vanish, which also zeros those determinants. Prefer the failed test with the fewest branches. Discard forced coincident points and coplanar subspaces. If the generic certificate passes, specialize to rational heights avoiding the exceptional hyperplanes and report the explicit points and exact count histogram."
  }
}
