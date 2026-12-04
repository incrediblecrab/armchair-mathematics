{
  "action": "deepen",
  "reason": "The last epoch found four velocities that pass the scalar tests but no footprints that cover the body. At b = 1/5 those velocities are rational, so their spatial compatibility can be tested exactly. For this equal-speed menu, stretching to the regular tetrahedron gives the largest budget for a counterexample.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Cover the moving rectangle R(t) = [−(1−t)/2,(1−t)/2] × [−t/2,t/2] by four footprints translated from midheight with velocities ±(3/4,1/4) and ±(1/4,−3/4). Let λ be four times their total footprint area. At transverse scale w = √2, a counterexample requires exactly λ < 3/(2√2).",
    "why": "All four squared speeds are 5/8. The physical price is λ/3 at w = √2, while half the minimum shadow is 1/(2√2). Thus the footprints may exceed the midheight square's area by about 6.07%; they need not tile it exactly.",
    "compute": "For even n, sample t = k/n on a grid of spacing δ = 1/(4n). Every rectangle boundary and every translation from midheight is grid aligned. Minimize the number M of selected footprint cells covering all sampled rectangle cells by integer set cover. For arbitrary Borel footprints, evaluating membership at a common offset in each cell and integrating gives λ ≥ 4δ²M, so a certified lower bound can exclude the menu. For a low-cost assignment, use its closed cells as footprints and check the entire tetrahedron by a rational polyhedral arrangement; add constraints at uncovered cells rather than treating sampled coverage as a witness. Compare rational prices by 8λ² < 9."
  }
}
