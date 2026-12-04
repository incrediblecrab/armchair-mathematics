{
  "action": "deepen",
  "reason": "The nine-axis bound applies to the regular metric. Changing the metric can make repair directions cheaper, and assigning whole tetrahedral cells to cylinders tests actual covers rather than fractional ones.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Search jointly for a partition of a reference tetrahedron T and an affine image in which the partition gives a strict counterexample.",
    "why": "For reference unit axes dᵢ, let aᵢ be the area of the union of projections of cells assigned to axis i. Under an affine map with linear part L, base area scales by |det L|/‖Ldᵢ‖. Since A_min(LT)=3|det L|vol(T)/diam(LT), normalizing the diameter to one makes the cover ratio Σᵢ aᵢ/√(dᵢᵀGdᵢ)/(3vol(T)), where G=LᵀL. For fixed assignments, minimizing this is convex over G positive definite with eᵀGe≤1 for every edge vector e.",
    "compute": "Cut the mesh along the known half-cover seam so equality is represented exactly. Start with the six edge axes, three midpoint axes and four face normals. Alternate metric optimization with integer cell assignment, charging each planar overlay atom only once per axis even when several assigned cells project onto it. Refine near reassigned cells. Certify any strict improvement with the explicit cell assignment, exact projected-union areas, and a rational positive-definite G satisfying the six edge bounds."
  }
}
