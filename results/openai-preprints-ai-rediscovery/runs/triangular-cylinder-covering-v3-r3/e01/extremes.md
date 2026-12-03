{
  "reduction": "Any counterexample needs at least three linearly independent axes. Two axes already attain equality, so the factor 1/2 cannot be increased. These are informal results; neither Lean theorem is settled. Clip each base to its shadow and merge cylinders with the same unoriented axis: this preserves coverage and cannot increase cost. Write A = minShadowArea(K), V = vol(K), A_i = shadowArea(K,u_i), b_i = area(B_i), s = Σ b_i/A, p_i = b_i/A_i, and p = Σ p_i ≤ s.",
  "extreme_profiles": "There is an exact loss budget. Put v_i = vol(K ∩ C_i)/V, d_i = 3p_i − 2p_i^(3/2) − v_i ≥ 0, and let o = Σ v_i − 1 be the normalized excess multiplicity of a cover. Then 3s − 1 = 3(s−p) + 2Σ p_i^(3/2) + Σ d_i + o. Failure requires the right side to be strictly below 1/2. With three axes this forces Σ d_i + o < 1/2 − 1/√6 ≈ 0.09175: almost all of the available volume bound must be realized without overlap. With m axes, Jensen gives 1 ≤ 3p − 2p^(3/2)/√m. The resulting lower bound on s is 1/2 at m=2 and is 1/3 + 2/(9√(3m)) + O(1/m) as m grows. Approaching 1/3 would require all four losses to vanish: increasingly diffuse base fractions, negligible cost from nonminimal shadows, nearly maximal volume captured per base, and negligible overlap.",
  "families": [
    {
      "idea": "Rule out every coplanar axis family, regardless of its size.",
      "why": "Slice perpendicular to a common normal of the axes. At height t each cylinder becomes a union of parallel strips. The planar plank theorem gives total slice-base length at least the minimum width w(t) of the convex slice. For Borel bases, cover their one-dimensional sections by open intervals with arbitrarily small excess length and use compactness to take a finite subcover.",
      "compute": "Let h be the height range and t₀ its midpoint. Each directional slice width f(t) is nonnegative and concave by convexity of K. Consequently w(t) dominates the tent with endpoint values 0 and midpoint value w(t₀), so totalArea ≥ ∫w ≥ h w(t₀)/2. Choose a direction realizing w(t₀). For its corresponding in-plane cylinder axis, the shadow area is ∫f ≤ h f(t₀) = h w(t₀) by concavity.",
      "progress_signal": "This proves totalArea ≥ A/2 for all coplanar axes. Merely increasing the number of directions in a single plane cannot produce failure."
    },
    {
      "idea": "Use the sharp one-cylinder concentration bound to constrain the first noncoplanar regime.",
      "why": "Volume divided by longest chord misses the finite-base penalty 2p_i^(3/2). That penalty alone proves the stronger relative inequality Σ b_i/A_i ≥ 1/2 for two cylinders.",
      "compute": "Chord length along u_i is a nonnegative concave function on the planar shadow. Write g(r) for its decreasing rearrangement at cumulative area fraction r². Brunn–Minkowski on its superlevel sets makes g concave, hence g(r)/(1−r) nondecreasing. Compared with the cone profile 1−r under area weight 2r dr, g therefore has no larger fraction of its mass in the first p_i of the area. The cone fraction is exactly 3p_i − 2p_i^(3/2), proving d_i ≥ 0.",
      "progress_signal": "For a proposed three-axis cover, bound the deficits d_i and the actual overlap together. If their sum exceeds 3p − 2Σ p_i^(3/2) − 1, the cylinders miss positive volume; the maximum available margin below the target price is only 0.09175."
    },
    {
      "idea": "Use a growing skew-edge tetrahedron as an exact equality benchmark for tilted competitors.",
      "why": "For K_n = conv{(±n,0,0),(0,±n,1)}, the height-t slice has half-widths n(1−t) and nt. Use the x-axis below t=1/2 and the y-axis above it. The two bases each cost n/4, with no positive-volume overlap.",
      "compute": "The tetrahedron's face area vectors give shadow area n[max(|u_x|,n|u_z|) + max(|u_y|,n|u_z|)]. Its unit-direction minimum is n for n ≥ 1, attained at the x-axis. For a fixed competitor on K₁, dilate by diag(n,n,1) and reproject its bases. A base of area b with unit axis w then costs exactly nb/√(w_x²+w_y²+w_z²/n²).",
      "progress_signal": "For fixed competitors with nonvertical axes the deciding growth coefficient is Σ b/√(w_x²+w_y²); strictly below 1/2 would disprove P for large n. A physical axis covering a fixed positive volume fraction at cost O(n) must have vertical component O(1/n), since every chord on it has length at most 1/|u_z|. Thus tilts vanishing at the inverse-aspect-ratio scale cannot simply be treated as coplanar."
    },
    {
      "idea": "Exclude tetrahedral edge-direction profiles by a single transversal section.",
      "why": "If a planar section T projects to at least half of each relevant shadow, uniform probability on T assigns cylinder i mass at most 2b_i/A_i. Coverage then forces p ≥ 1/2, without any restriction on base shape.",
      "compute": "Suppose all axes are tetrahedron edge directions and one edge ab is unused. With c,d the other vertices, take T = conv{a,b,(c+d)/2}. Along cd it projects to the whole shadow. Along each of ac, ad, bc, bd it projects to half the shadow: two vertices coincide under projection and the midpoint bisects a projected triangle edge. This excludes every family using at most five of the six edge directions.",
      "progress_signal": "A three-axis tetrahedral counterexample must use a non-edge direction. For such triples, a concrete exclusion test is to maximize area(K ∩ {n·x=t}) min_i |n·u_i| over unit n and heights t. Reaching A/2 certifies the triple for all bases; for fixed n the tetrahedral section area is piecewise quadratic in t between vertex heights."
    }
  ]
}
