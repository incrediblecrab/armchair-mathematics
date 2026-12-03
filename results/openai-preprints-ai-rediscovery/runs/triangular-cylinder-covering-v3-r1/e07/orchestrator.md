{
  "action": "deepen",
  "direction": "notP",
  "reason": "Perturb the body rather than the cylinder velocities. A tetrahedron with just two opposite diameter edges still attains equality, but unlike the regular tetrahedron it has slack in the four cross-edge shadow directions. A triangular bipyramid is the smallest non-tetrahedral perturbation that can exploit this.",
  "hypothesis": {
    "idea": "Start with a tetrahedron whose edges 12 and 34 both have diameter D and all other edges are shorter. Add a fifth vertex with barycentric coordinates ((1+s+t)a, (1+s+t)(1-a), -s, -t), where 0<a<1 and s,t>0 are small. Keep the two original edge cylinders, then cover only the residual portions of the two exposed facet caps, allowing a separate oblique axis for each.",
    "why": "The original opposite-edge cover costs 3 vol(T)/(2D), exactly half the minimum shadow. The two negative barycentric coordinates make both diameter-axis shadows grow: along 12 the new point crosses two sides of the projected triangle, and along 34 it crosses the side opposite the projected edge. The question is whether the clipped caps cost less than half the growth of the true minimum shadow.",
    "compute": "Set s=εs₀ and t=εt₀. Clip each cap by the original cylinder boundaries and price the union of its residual polygons after projection, not the projection of the whole cap. Compare one-sided cost slopes against the minimum-shadow slope computed from all brightness-polar vertices, including directions newly created by the fifth vertex. Vary the tetrahedral metric, a, s₀/t₀ and the edge-cylinder switch level. For any strict slope advantage, certify a finite rational ε by exact polygon areas and pointwise cell coverage."
  }
}
