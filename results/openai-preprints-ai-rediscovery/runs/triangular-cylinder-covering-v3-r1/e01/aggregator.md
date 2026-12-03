[
  {
    "idea": "Add one oblique rectangular cylinder to the sharp two-cylinder tetrahedron cover, then trim the original bases optimally within each horizontal slice.",
    "why": "This is the cheapest direct counterexample search: four scalar parameters, exact piecewise-linear integration, and only three bases to formalize if it succeeds.",
    "compute": "Use vertices (±1,0,0), (0,±1,h), h=√2. At height ht the slice is [−(1−t),1−t] × [−t,t]. Give the third cylinder an a-by-b horizontal rectangle centered at (p(t−1/2),q(t−1/2)). If r(t),s(t) are its coordinate overlap lengths with the slice, the saving over the original cover is h∫₀¹ S(t)dt, where S=max(0,r+s−2 max(t,1−t)). Test p,q=0,1/4,…,4 and a,b=1/8,2/8,…,2 by splitting at endpoint crossings and zeros.",
    "progress_signal": "The original cost is h/2. A tuple with (p²+q²+2)(∫₀¹ S)²>a²b² pays for the third base with a strict surplus and gives explicit polygonal bases. A miss excludes only the tested tuples."
  },
  {
    "idea": "Run one mixed-axis tetrahedron tile search, screening by fractional cover cost before solving the binary problem.",
    "why": "For the regular tetrahedron T of edge length L, the density (1_T+1_O)/L, with O={max λᵢ≤1/2}, already proves the sharp half bound for all edge-only covers. Midpoint axes and altitudes violate its chord bound. The edge-only search on the 7/8 truncation can also be dropped: restricting this density retains 191/192 of its mass, more than the retained 31/32 of minimum shadow area.",
    "compute": "Use the four sign-triple vertices of product +1. Start with quarter meshes: complementary barycentric coordinates for the six edges, Cartesian shadow coordinates for the three midpoint axes, and differences of the other three barycentric coordinates for each altitude. Include the edge cuts λⱼ+λₖ=1/2. Overlay the pulled-back cuts, impose one covering constraint per open 3-cell, and charge each closed tile its actual projected area. Test edge-plus-midpoint and edge-plus-altitude instances before pooling directions or refining. Use exact algebraic costs and do not impose symmetry on binary choices.",
    "progress_signal": "Two opposite edge bases must reproduce cost √2. A fractional dual bound of √2 excludes that mesh even for multiple covers. A fractional saving alone is not a counterexample; a binary cost below √2 gives a finite one-cover witness, with boundaries covered by closedness."
  },
  {
    "idea": "Cut the regular tetrahedron into two polytopes and choose the best slicing direction independently on each piece.",
    "why": "This searches whole families of polygonal bases without a binary solver. For a polytope Q and unit slice normal e, the integral Fₑ(Q) of minimum slice width is achievable: a minimizing strip runs along a slice edge, and only finitely many edge directions occur.",
    "compute": "On the sign-triple tetrahedron first recover Fₓ(T)=∫₋₁¹√2(1−|t|)dt=√2. Enumerate interior cuts n·x=k/2 with primitive integral n of sup norm at most 2. On each side test normalized primitive slice normals from the same box. Between vertex heights, slice vertices vary affinely; split further where candidate widths change order and integrate exactly.",
    "progress_signal": "A sum below √2 gives the cut, strip directions, and base polygons for a counterexample candidate. Failure excludes only the enumerated cuts and normals."
  },
  {
    "idea": "Optimize each promising mixed-axis tetrahedral cover over its entire affine orbit.",
    "why": "A cover that misses the target in regular position may succeed after a shear. For a fixed cover this needs only six matrix variables, and the minimum over shadow directions has an exact formula.",
    "compute": "Transport the cover to Δ=conv(0,e₁,e₂,e₃), with unit axes uᵢ and base areas bᵢ. Verify minShadowArea(TΔ)=|det T|/(2 max_d ‖Td‖), where d ranges over the six edge vectors: the homogeneous brightness h(v)=(Σ|vⱼ|+|Σvⱼ|)/4 satisfies {2h≤1}=Δ−Δ. With Q=TᵀT, minimize 2Σ bᵢ/√(uᵢᵀQuᵢ) subject to Q positive definite and dᵀQd≤1. Scaling makes one edge constraint tight at the normalized cost.",
    "progress_signal": "A rational feasible Q with objective below 1/2 certifies a strict affine-image candidate without sampling shadow directions. A certified lower bound excludes the entire orbit of that cover."
  },
  {
    "idea": "Prove the half bound for all covers whose axes lie in one plane.",
    "why": "This would force every counterexample to use three linearly independent directions. Unlike the tetrahedron searches, it applies to arbitrary convex bodies and arbitrary measurable bases.",
    "compute": "Slice normal to the axis plane. Write h for the physical height range and Wᵥ(s) for slice width in direction v at normalized height s∈[−1,1]. First prove by convex interpolation that Wᵥ(s)≥(1−|s|)Wᵥ(0) and Wᵥ(s)+Wᵥ(−s)≤2Wᵥ(0). For w=minᵥ Wᵥ(0), planar Bang on each compact slice gives totalArea≥hw/2 after integration; approximate the Borel base fibers from outside by open intervals to apply the finite plank theorem. Using a minimizing v, the second width inequality gives a shadow of area at most hw.",
    "progress_signal": "A Lean theorem with the extra hypothesis `∃ n : Space, ‖n‖ = 1 ∧ ∀ i, inner ℝ n (c i).axis = 0` would settle the entire coplanar-axis case. The two width inequalities are checkable milestones independent of formalizing Bang."
  },
  {
    "idea": "Normalize parallel classes and eliminate the last base exactly in polyhedral searches.",
    "why": "This is a low-cost Lean reduction useful in either direction. A cylinder with axis ±u tests only one projected point, so splitting a base among parallel cylinders cannot save area.",
    "compute": "Prove `z ∈ c.carrier ↔ projection c.axis z ∈ c.base` by expanding the witnesses and using `c.unit_axis` and `c.perpendicular`. Prove `projection (-u) z = projection u z`, then merge each parallel class by finite union. For a polyhedral search with all other cylinders fixed, project the uncovered residual onto u⊥ and use that projection as the last base; it is Borel in this setting.",
    "progress_signal": "Finite measure subadditivity before `ENNReal.toReal` gives the stronger all-parallel result `minShadowArea K ≤ totalArea c`. In a mixed polyhedral search, the residual projection gives the exact remaining cost rather than a tile approximation."
  },
  {
    "idea": "Search for a continuous-cover certificate for the six edge and three midpoint directions using a finite density LP.",
    "why": "This is distinct from a tile-cover dual: success would control arbitrary measurable bases in the nine directions, not just bases drawn from a mesh.",
    "compute": "On the regular tetrahedron partition by λᵢ=j/4 for j=1,2,3. Assign nonnegative symmetry-invariant cell densities, require total mass equal to half the minimum shadow, and bound chord integrals by 1. For each axis, overlay the projected cell edges. The integral is affine on each open shadow chamber, so impose the bounds at its one-sided vertex limits; cell boundaries may be assigned density zero.",
    "progress_signal": "Exact feasible weights prove the nine-direction bound by Fubini. Infeasibility excludes only this density subdivision, not arbitrary densities or covers."
  },
  {
    "idea": "Prove a quantitative neighborhood of the parallelepiped case using one explicitly chosen inscribed ellipsoid.",
    "why": "This gives a body-class theorem for arbitrary axes. The first step is a small matrix identity, and the resulting constant is stronger than what is needed for parallelepipeds alone.",
    "compute": "For C=T[−1,1]³ normalize the longest column of T to length 1. Put Q=TᵀT, replace its diagonal by ones to obtain R, and set S=(3I−R)/2. Verify 4 adj(S)=3R+adj(R), hence S>0 and Q≤(4/3)adj(S). The ellipsoid E=T S^(1/2)B lies in C since diag(S)=1. Use the ellipsoid projection formula and its measure with uniform planar projections to obtain minShadowArea(E)≥(π√3/8) minShadowArea(C).",
    "progress_signal": "This would prove the requested bound whenever C⊆K⊆x+dC with d²≤π√3/4. The cofactor identity and ellipsoid inclusion can be checked before undertaking the projection-measure formalization."
  },
  {
    "idea": "Use middle-slice rigidity as a necessary test for any all-direction tetrahedral density certificate.",
    "why": "The sharp opposite-edge cover forces equality slice by slice. This supplies boundary data for a density search rather than merely another candidate weight.",
    "compute": "In the rectangular slices [−(1−t),1−t] × [−t,t], projection domination bounds mass per unit physical height by 2 min(t,1−t). A sharp measure must attain this almost everywhere. Take a weak limit of good slices as t→1/2. It has mass one on the unit square and every directional marginal has density at most one. The two coordinate marginals are uniform, so covariance has trace 1/6. Every unit-direction variance is at least 1/12, forcing equality and therefore a centered uniform marginal in every direction.",
    "progress_signal": "Cramér–Wold then forces the middle-slice density to be 1/(π√(1/4−x²−y²)) on the radius-1/2 disk. Any proposed extension must respect this limit in all three opposite-edge slicings; rigidity alone does not prove P."
  },
  {
    "idea": "Reduce arbitrary measurable bases to finite open round-tube covers without losing a strict violation.",
    "why": "This turns a geometric counterexample search into an escape-point feasibility problem while preserving the original pointwise covering requirement.",
    "compute": "In each base plane, enlarge a finite-area Borel base to an open set with arbitrarily small area excess. Pack it by disjoint open Vitali disks up to a null remainder; cover that remainder by squares of arbitrarily small total area and then by slightly larger open disks. Pull the countable disk covers back to open tubes and use compactness of K to extract a finite subcover.",
    "progress_signal": "The precise Lean milestone is a finite round-tube cover of cost at most `totalArea c + ε` for every ε>0. Taking ε below a strict violation gap proves equivalence; an almost-everywhere disk cover would not suffice."
  },
  {
    "idea": "Test translated, clipped ball densities against an exact tetrahedral baseline.",
    "why": "Clipping preserves line domination and gives a checkable all-direction bound. For reaching equality, prioritize supports that reach the tetrahedral edges: a finite union of inscribed positive-radius balls misses every edge, leaving positive area unused in a sharp opposite-edge cover.",
    "compute": "For the sign-triple tetrahedron set r=1/√3. Verify that clipping the centered density 1/(π√(R²−‖x‖²)) to T retains mass πR²−4[R² arccos(r/R)−r√(R²−r²)] for r≤R≤1. Its maximum on this interval is 4/3 at R=√2r. Then test a symmetric mixture with four balls centered at t times the vertices, evaluating line integrals between the actual clipped chord endpoints.",
    "progress_signal": "A certified mass above 4/3 improves the baseline; mass √2 with every line integral at most 1 would settle the regular tetrahedron for arbitrary axes. Neither result alone settles general K."
  }
]
