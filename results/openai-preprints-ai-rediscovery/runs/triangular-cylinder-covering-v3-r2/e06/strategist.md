[
  {
    "idea": "Prove P first for every parallelepiped and unrestricted axes by constructing an adapted inscribed ellipsoid, then extend the construction to zonotopes.",
    "why": "For K = T[-1,1]³, normalize the longest column of T to have length 1. Put G = TᵀT, H = G + diag(1−Gᵢᵢ), and Q = (3I−H)/2. Then Q is positive definite with diagonal 1, so E = T Q^(1/2) B₂³ lies in K. The identity 4 adj(Q) = 3H + adj(H) gives G ≤ (4/3) adj(Q). Consequently A_min(E) ≥ (π√3/8) A_min(K), strictly better than half, even for arbitrarily sheared boxes.",
    "compute": "Check the adjugate identity by polynomial normalization and the shadow ratio using A_min(K) = 4|det T|. For the covering step, project uniform measure on S³ to its first three coordinates: every two-coordinate marginal is uniform on the disk. Its affine image on E therefore charges each cylinder by at most its base area divided by A_min(E).",
    "progress_signal": "A Lean lemma giving the π√3/8 bound for the full affine cube family, without discretizing axes. The next test is a four-generator zonotope V[-1,1]⁴: search for Q ≥ 0 with diagonal 1 whose inscribed ellipsoid V Q^(1/2) B₂⁴ still clears half."
  },
  {
    "idea": "Construct a counterexample backwards: fix three triangular cylinders with independent axes, then grow a convex polytope inside their union using separating planes.",
    "why": "Write cylinder i as three inequalities gᵢⱼ(z) ≤ 0. For each of the 27 choices of one facet jᵢ per cylinder, impose Σᵢ λᵢ gᵢⱼᵢ(z) ≤ 0 with nonnegative weights summing to one, chosen separately for that tuple. The intersection K of these halfspaces is covered exactly: any point outside all cylinders strictly violates all three selected facets for some tuple. This lets the body change combinatorial type without ever introducing an unchecked coverage gap.",
    "compute": "Seed two cylinders with the sharp triangular bases, trim their seam ends, and place the third on an oblique axis such as (1,2,3). For a trial five- or six-vertex rational hull, finding separator weights that retain every vertex is an LP per tuple. Expand the resulting bounded intersection and evaluate its minimum brightness at cross products of pairs of facet normals.",
    "progress_signal": "Each feasible rational iterate gives an explicit all-point cover and an exactly comparable area ratio, not a voxel estimate. A full-dimensional iterate with 2 totalArea < minShadowArea supplies the object to formalize for answer_notP."
  },
  {
    "idea": "Attack P for three independent axes by exact product-grid compression and bipartite minimum cuts, retaining the integrality of the cover.",
    "why": "Use the three unit axes as columns of a coordinate matrix U. Each base then costs |det U| times its coordinate-pair area. For a union of Cartesian grid boxes, the optimum over arbitrary Borel bases equals the minimum weight of coordinate-pair cells hitting every box. To get the nontrivial direction, sample one uniform coordinate independently in each interval of each axis, reusing it across all boxes. Every realization gives a discrete cover, and its expected cost is at most the Borel cost.",
    "compute": "Prove the compression lemma first. Then branch on the selected xy cells: in each z layer the unhit boxes form a bipartite graph on x and y intervals, and the remaining optimum is a weighted vertex cover computed by min-cut. Use nested inner grids of rational convex hulls for which the volume-over-diameter bound misses half.",
    "progress_signal": "An exact cut lower bound on an inner grid applies to every Borel cover of the original body in those directions. The positive target is a convex-grid inequality reaching half the smallest coordinate-pair shadow area up to a vanishing boundary error; that would settle all independent triples under every affine realization."
  }
]
