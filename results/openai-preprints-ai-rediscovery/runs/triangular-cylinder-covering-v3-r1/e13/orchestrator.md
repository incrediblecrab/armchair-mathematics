{
  "action": "deepen",
  "direction": "notP",
  "reason": "The last search fixed the axes before assigning cells. Reverse that order: search for groups of cells that are cheap to cover, letting each group choose its best axis. This preserves pointwise coverage and can discover directions outside the tested menus.",
  "hypothesis": {
    "idea": "Start with a rational mesh of the tetrahedron that respects the middle plane of the opposite-edge equality cover. Allow clusters to cross that plane. Price a cluster by the minimum shadow area of the convex hull of its cells; the corresponding single cylinder covers the entire cluster.",
    "why": "The two half-tetrahedra give an exact half-cost incumbent on every such mesh. A cluster crossing the middle plane can replace portions of both cylinders at once. For a polyhedral cluster with facet area vectors N_F, its brightness is h(v)=Σ_F|N_F·v|/2. The minimum of h(v)/‖v‖ is attained on a ray perpendicular to two independent facet normals, so pricing requires no angular grid.",
    "compute": "Enumerate convex clusters on coarse meshes, include both equality halves, and solve the weighted integer set-cover problem on whole cells. Refine near the interfaces of competing covers and repeat on rational deformations that move middle-section vertices independently of the tetrahedron vertices. For a strict hit, certify cell containment and compare the selected prices against half the body's minimum shadow using rational facet vectors and outward square-root bounds. A mesh optimum without a strict hit is not a continuous lower bound."
  }
}
