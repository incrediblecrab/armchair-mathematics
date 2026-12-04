{
  "action": "extremes",
  "reason": "Test increasing planar grids rather than sampling five angles and one tilt at a time. One two-dimensional polytope calculation tests every singular-value ratio on a grid. Any strict planar violation survives on sufficiently dense grids; a negative result also gives a quantitative bound between grid points.",
  "hypothesis": {
    "idea": "A many-setting facet, rather than a single CHSH pair, cuts the unit disk in the (a,b) plane. For fixed planar setting grids U,V, compute the polygon K of parameters for which C_ij = a U_i1 V_j1 + b U_i2 V_j2 belongs to the classical correlation polytope.",
    "why": "A facet αa+δb≤c cuts the disk exactly when α²+δ²>c²; equality is only tangency. Singular-value decomposition absorbs the two axis rotations into the setting vectors, so nested dense grids eventually detect any planar counterexample, including every possible five-row violation.",
    "compute": "Use rational circle points ((q²−p²),2pq)/(q²+p²) for 0≤p≤q, with coordinate reflections modulo overall sign. Start with q≤4 on Alice and q≤8 on Bob. Trace K by exact LP support queries; price sign atoms by enumerating Alice signs and optimizing Bob signs independently. For a cutting facet, extract its dual Bell matrix M, enumerate β_C=max_s ‖Mᵀs‖₁, and report U,V and the exact ‖UᵀMV‖_F². If no facet cuts, compute the centered inradii ρ_U,ρ_V of conv(±U),conv(±V): by convex interpolation the unrestricted planar ratio is then at most 1/(ρ_Uρ_V)."
  }
}
