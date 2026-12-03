[
  {
    "idea": "Choose a median triangle after seeing the third axis. This targets every tetrahedron with two opposite-edge directions and one arbitrary additional direction.",
    "why": "Four triangles work equally well for the two edge directions. Choosing among them removes the fixed-sheet obstruction for the third direction, without a three-dimensional integration argument.",
    "compute": "Write K = AT+c with T = {0≤t≤1, |x|≤1−t, |y|≤t}, J=|det A| and D=diam(K). Each sheet x=σy+q(t−1/2), σ=±1, q=±2, has dy dt area 1/2. For a physical unit axis Ad its projection Jacobian is J|d_x−σd_y−qd_t|. Choose signs attaining J(|d_x|+|d_y|+2|d_t|)≥2J/D, since ‖Ae_x‖,‖Ae_y‖≤D/2 and ‖Ae_t‖≤D. The same sheet meets this bound for both edge axes.",
    "progress_signal": "A Lean lemma transferring the sheet measure through each projection gives totalArea ≥ J/D = A_min(K)/2 for the whole triple family."
  },
  {
    "idea": "Search for a counterexample with one affine metric shared by an explicit body and its entire cover.",
    "why": "A strict feasible metric gives an actual counterexample candidate, unlike independent directional discounts. Start outside the proved small-cap range and reuse the same metric test for cell or pixel covers.",
    "compute": "Start with H=conv(T ∪ {(11/24,0,2/3),(0,11/24,1/3)}) in the preceding chart. Test covers by clipped 1/8-grid pixels in (y,t), (x,t), (y,x+t), (x,y−t). Compute b_H(v)=½Σ_F|N_F·v| using facet area vectors. For a fixed cover put b_i=‖d_i‖area(B_i). Test G positive definite, vᵀGv≤1 at every vertex of {b_H≤1}, and Σ_i b_i/√(d_iᵀGd_i)<1/2. The normalization follows from A_min(AH)/|det A|=1/max_{b_H(v)≤1}‖Av‖.",
    "progress_signal": "A rational G, exact coverage of H by the selected pixels, and a certified strict objective bound identify one affine image violating P. Infeasibility excludes only the tested cover."
  },
  {
    "idea": "Derive the forced middle-slice law of a sharp all-axis measure on the sharp tetrahedron.",
    "why": "This inexpensive necessity test can distinguish density searches that might attain the target from those that can only approach it.",
    "compute": "On T_b={0≤t≤1, |x|≤b(1−t), |y|≤bt}, put a=b/2. Equality in the two-cylinder cover fixes the mass in slabs about t=1/2. Divide by slab thickness: any limiting trace has mass 2a, uniform coordinate marginals on [−a,a], and every line projection dominated by length. After normalization each marginal has variance at least a²/3 by the density cap. Variances of an orthogonal pair sum to 2a²/3, forcing every marginal to be uniform. Identify the trace from its projections.",
    "progress_signal": "A proof that the trace is the disk density 1/(π√(a²−r²)) rules out every bounded spatial density attaining the sharp all-axis mass, but not singular certificates or P."
  },
  {
    "idea": "Use a bilinear sheet for a spanning triple containing two incident edges.",
    "why": "This complements the opposite-edge result: one graph tests joint coverage and gives strict slack that survives every invertible affine deformation of the specified body and axes.",
    "compute": "In H=conv{000,100,010,111}, check max(0,x+y−1)≤xy≤min(x,y). On z=xy use mass min(x,y,1/2) dx dy. Its xz and yz projection Jacobians are x and y, and its xy projection density is at most 1/2. Thus β_xz+β_yz+β_xy/2≥∫₀^{1/2}(1−s)²ds=7/24 for the merged coordinate bases.",
    "progress_signal": "Affine transfer gives totalArea ≥ 7|det A|/(24D) > |det A|/(4D)=A_min(AH)/2, using ‖Ae_x‖,‖Ae_y‖≤D and ‖Ae_z‖≤2D."
  },
  {
    "idea": "Price the hole left by three incident-edge threshold cylinders using an inscribed tetrahedron.",
    "why": "This is a low-cost joint coverage test precisely where summing individual captured volumes fails. It allows the repair cylinder to have any axis.",
    "compute": "For cylinders λ₀+λ_j≥t_j, 0≤t_j≤1, set r=max(0,min(t₁,t₂,t₃,(Σt_j−1)/2)). If r>0, choose w₀=0 and 0≤w_j≤t_j−r summing to 1−r. The interior of w+rΔ misses all three cylinders, so a single repair costs at least r²A_min. Prove Σ(1−t_j)²+r²≥1/2 by splitting on the active minimum: use (1−t_j)²+t_j²≥1/2 for a coordinate minimum and Cauchy–Schwarz for the sum branch.",
    "progress_signal": "An exact exclusion for this four-cylinder family on every tetrahedron; at t₁=t₂=t₃=3/5 the joint lower bound is 16/25 of A_min."
  },
  {
    "idea": "Smooth finite-direction mass certificates into all-direction lower bounds with an explicit loss.",
    "why": "This gives finite computations a rigorous path toward the unrestricted problem. It requires feasible mass weights, not whole-cell covering optima.",
    "compute": "Suppose concentric balls of radii r and R bound K from inside and outside. For mesh mass M in K with projected pixel masses at most pixel area on a δ-net, let e=Rδ+η, where η bounds pixel diameter. Rotate to a net axis to bound the mass in any projected radius-ρ disk by π(ρ+e)². Convolve with the radius-ρ ball law, shrink by r/(r+ρ), and rescale mass to restore projection density ≤1. Taking ρ=√(re) gives certified mass M/(1+√(e/r))⁴.",
    "progress_signal": "First prove the loss formula independently of any optimizer. A sequence of feasible weights whose corrected masses approach A_min(K)/2 would prove the bound for that K."
  },
  {
    "idea": "Repair the regular tetrahedron’s density while preserving all six edge projections, then test all parallel lines in the three midpoint directions.",
    "why": "Edge-parallel differences give explicit admissible changes. An exact finite-direction test distinguishes a genuine repair from merely lowering three central chord values.",
    "compute": "Apply one small translation difference per edge to a cube indicator to obtain F. Set H=F∗F̃ with support inside the central octahedron. Check X_eH=0 on every edge axis and X_uH(0)=‖X_uF‖₂²>0 on non-edge axes. Then test a permutation-symmetric nonnegative density on the λ_i=j/16 arrangement: preserve the edge X-rays of 1_K+1_O and cap the three midpoint X-rays by the diameter. For piecewise constant densities, check one-sided vertex values on each projected chamber, where chord integrals are affine.",
    "progress_signal": "An exact feasible LP solution certifies nine directions at sharp mass. A decrease on central chords alone does not certify even the three midpoint directions; infeasibility excludes only the chosen grid ansatz."
  },
  {
    "idea": "Use infinitesimal tilts to constrain conditional second moments on saturated edge projections.",
    "why": "These necessary conditions test a continuum of nearby axes without assuming a smooth density. They can reject candidate measures before an expensive angular search.",
    "compute": "Write x for the axial coordinate and y for the planar offset. On a saturated triangle test a nonnegative C² function φ. The tilted projection gives ∫φ(y−txv)dμ≤(1+t²)^(−1/2)∫φ dy, with equality at zero. Take the symmetric second difference to get ∫x²∂²_vφ dμ≤−∫φ dy. Start with φ=(ℓ₁ℓ₂ℓ₃)³ on the triangle, zero outside, for its barycentric coordinates ℓ_i.",
    "progress_signal": "Exact moment inequalities for all six triangles provide rejection tests for sharp dual candidates. Incompatibility would obstruct a sharp measure, not disprove P."
  },
  {
    "idea": "Localize the volume tests while sharing each base’s area variables across all tested regions.",
    "why": "Unlike the excluded scalar capture argument, this charges the same projected area consistently wherever a cylinder meets multiple slabs or cells.",
    "compute": "First check the slab identity for C={λ_j≤t} and τ(d)=Σ(d_i)₊=1: vol(C∩(C−rd))/V=(1−r)³−max(1−r−max(t−r|d_j|,0),0)³ for 0≤r,t≤1, with d interpreted as a barycentric displacement. At t=1/4 derive the required spend of at least 5(A_min/2)/64 on |d_j|<3/4 under a half-area budget. For the six edge and three midpoint axes, overlay the shadows of the four corner tetrahedra and eight central tetrahedra. Use one area variable per axis and overlay atom in every parent and cell capture constraint.",
    "progress_signal": "Exact infeasibility below half area certifies the nine-direction subcase; feasibility identifies a limitation of the relaxation, not a cover."
  },
  {
    "idea": "Use one random lattice shift to certify measurable-cover lower bounds for several rational axes simultaneously.",
    "why": "The shared shift preserves every lattice-line incidence. This makes an integer hitting optimum a lower bound rather than the upper bound obtained by assigning whole voxels to cylinders.",
    "compute": "For primitive integer d, show the projection of δℤ³ has covolume δ²/‖d‖ and the projected shift is uniform modulo that lattice. A base B therefore hits area(B)‖d‖/δ² projected sites in expectation. At δ=1/8, take the parity-vertex regular tetrahedron, retain k with δ(k+[0,1]³)⊆K, and solve the exact line-hitting problem for its six edge and three coordinate directions, charging δ²/‖d‖ per line.",
    "progress_signal": "A certified integer lower bound transfers directly to measurable covers in those nine directions. Refinement must reach or converge to √2 for the sharp subcase; it does not address unlisted axes."
  }
]
