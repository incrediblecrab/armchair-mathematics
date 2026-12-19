{
  "action": "deepen",
  "reason": "Every design occupying all three vertices of a triangle forces −Λv into the tangent cone at each vertex v. An exact result for such inward-pointing triangles would settle every surviving triangle-cycle case at once, without a slope-sign restriction.",
  "hypothesis": {
    "idea": "For an inward-pointing triangle, the dictionary attains every Pareto vertex of the moment relaxation that imposes centering and E[uv]=0 but drops cable feasibility.",
    "why": "Write the barycentric coordinates as ℓᵢ=cᵢ+dᵢu+eᵢv. Every design satisfies Gᵢⱼ=E[ℓᵢℓⱼ]=cᵢcⱼ+A dᵢdⱼ+B eᵢeⱼ≥0. At any positive vertex of the resulting outer polygon in (A,B), two off-diagonal inequalities are tight. They share an index i, so the target law reduces to the apex h=vᵢ and its opposite side. The remaining 2×2 block of G is positive semidefinite and entrywise nonnegative, giving valid conditional first and second moments on that side.",
    "compute": "Parameterize the opposite side by x(s)=vⱼ+sD, 0≤s≤1, and write Λx=κ(s)(x−h)+q(s)D. Inwardness gives κ≥0 and q(0)≤0≤q(1). The torque identity E[det(x−h,Λx)]=0 gives E_side[q]=0. Since q is quadratic, intersect this linear moment constraint with m²≤t≤m, where m=E_side[s] and t=E_side[s²]. Each end of the intersection is a root atom or a law on {0,1}; mixing recovers the target moments using only leaf roots and vertices. Set J_xh=p_xκ(s); the single side-endpoint cable carries the residual J₀₁=−p₀q(0)=p₁q(1). Verify the q≡0 case using the side’s axis crossing and endpoints, and the Pareto axis intercepts using axis pairs. If these checks close, exclude all inward-pointing triangles from further counterexample searches."
  }
}
