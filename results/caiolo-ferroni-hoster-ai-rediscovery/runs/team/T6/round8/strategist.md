[
  {
    "id": "H1",
    "idea": "Test duals of rank-four matroids with a long line and two shorter lines. Move one attachment point while keeping every line size fixed: this changes whether the two short lines span a plane, a distinction unavailable in the rank-three search.",
    "why": "The shrinking near-pencil separator margin motivates this test, but is not itself evidence of a root collision. Attaching both short lines at the same point makes them coplanar; attaching them at distinct points makes them skew. Comparing the pair isolates the effect of line-plane incidences on the dual polynomial.",
    "compute": "Take an m-point line L and attach u and v new points on lines through p₁,p₂ in L, in independent directions modulo L. For T, let kᵢ count its new points on line i. The primal rank is 1[k₁>0]+1[k₂>0]+min(2,|(T∩L)∪{pᵢ:kᵢ≥2}|). Test p₁=p₂ versus p₁≠p₂ for m=6,…,30 and (u,v)=(3,3),(3,4),(4,4). Use r_M(S)=|S|−4+r_primal(E∖S) for the dual M. Group flats by attachment-point membership and the three remaining counts; use binomial containment multiplicities in Propositions 4.6–4.7 to compute H* and its Γ exactly.",
    "progress_signal": "A negative-axis Sturm count below the square-free degree of Γ, together with the parameters and exact H*, certifies failure. Otherwise, compare the smallest ratio of consecutive distinct root magnitudes using rational isolating intervals: a ratio approaching 1 in only one attachment pattern identifies a collision to pursue. Loss of an Eulerian separator alone does not."
  },
  {
    "id": "H2",
    "idea": "Search the cubic determinant locus of ternary conics in PG(5,q), rather than another quadratic-form mask.",
    "why": "Two projective planes can lie entirely inside the determinant locus yet respond differently to deletion: conics divisible by a fixed linear form are all split or double lines, whereas binary quadratics in two fixed variables include nonsplit pairs. Selecting by factorization type changes flags through these two plane types differently. The one-form 4/5 bound does not cover this mechanism.",
    "compute": "For q=3, then 5, use projective symmetric 3×3 matrices as columns in six coordinates. Test all 15 nonempty unions of the four types: rank one, split rank two, nonsplit rank two, and rank three. Compute ambient subspace orbits under congruence by GL(3,q). Obtain all-rank containment counts from adjacent-rank orbit matrices by dividing out the number of complete flags in each quotient. Only then keep subspaces spanned by their retained points. Compute Γ=a+bt+ct² from the resulting rank-six flag counts.",
    "progress_signal": "Report the exact maximum of 4ac/b² and its mask at each field size, alongside the full-PG and one-form controls at the same q. A value above 4/5 beats the entire one-form bound; only a value above 1 certifies failure. On a hit, the mask and H*=a(1+x)⁵+bx(1+x)³+cx²(1+x), with b²−4ac<0, give the witness."
  },
  {
    "id": "H3",
    "idea": "Test rank-seven gain-graph matroids with two cliques joined by several bridges, and settle every gain-group order for each bridge pattern rather than sampling orders.",
    "why": "Without bridges the flat lattice is a product. Two or more bridges can create a cycle across the cliques: consistent gains give a balanced block, while inconsistent gains span coordinate axes. The group order changes the multiplicities of these flags, so a cubic root collision could occur beyond the small orders tested directly.",
    "compute": "Take cliques on u₁,u₂,u₃ and v₁,…,v₄. Allow any subset of the six bridges uᵢvᵢ,uᵢvᵢ₊₁, cycling indices through 1,2,3. Use columns eᵢ and eᵢ−ζᵏeⱼ for each edge and 0≤k<m, with ζ a primitive mth root of unity. Count flags by a zero block Z of spanned axes and a partition of the remaining vertices into connected blocks carrying relative gains. Descending a flag, a block B leaving Z has m^(|B|−1) gain choices; further splits inherit their gains. Each vertex leaves Z at most once, so every flag count has degree at most six in m. Interpolate the four Γ coefficients at m=1,…,7 for each bridge pattern.",
    "progress_signal": "Isolate the real zeros of the cubic discriminant as a polynomial in m and test its sign on integer orders m≥1, checking degree drops separately. A negative interval containing an integer gives an explicit graph, order, exact H* and discriminant certificate; an interval between integers does not. Excluding all integer orders for all 64 patterns would strengthen the current evidence favoring the conjecture."
  }
]
