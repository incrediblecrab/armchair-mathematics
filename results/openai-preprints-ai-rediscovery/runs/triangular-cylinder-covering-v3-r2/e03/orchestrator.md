{
  "action": "deepen",
  "reason": "The previous searches varied covers of a fixed tetrahedron. Varying the body as well opens a different route: at a sharp example, it suffices to make the minimum shadow grow more than twice as fast as the cover cost.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Perturb Kₙ by adding rational vertices just beyond two adjacent sloping faces. Partition the perturbed hull into two bulk cells and thin caps, allowing a cap cylinder to run along a sloping edge outside the plane of the two original axes.",
    "why": "For n > 2 only the two original axis directions minimize brightness. Moving both corresponding shadow boundaries can give a first-order gain, while a cap has only first-order projection cost along a direction tangent to its limiting face. The sign of the difference is not known.",
    "compute": "Vary the vertex displacements and partition planes together. For each convex cell and for the hull, compute minimum brightness from facet area vectors at normalized crosses of nonparallel facet normals. Test the first nonzero term of twice the sum of cell minima minus the hull minimum. If negative, specialize to rational coordinates and certify the strict inequality exactly; the cell partition supplies coverage."
  }
}
