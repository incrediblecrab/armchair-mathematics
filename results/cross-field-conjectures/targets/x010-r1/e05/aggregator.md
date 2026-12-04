[
  {
    "idea": "Test the two-rail quadrilateral at its known capacity. Set L(u)=(u,(5u+11)/2), R(u)=(u,2u−6), z=−1001/337, r₀=455/118 and ε=1/64. At ρ=r₀−ε take the hull of L(z−ε²), L(−1+3ε), R(2−ε), R(4+2ε).",
    "why": "Highest priority: one small feasibility LP decides equality at this parameter. The old optimizer survives, but none of its four sites is a vertex and the left tangency moves outside the shortened extension. The slack product identifies every possible equality contact in advance.",
    "compute": "Recover the four-site design on L(z), L(−1), R(2), R(4) at r₀ from (2.1). Replace its cables by θJᵢⱼ+(1−θ)pᵢpⱼ, θ=(ρ−1)/(r₀−1); its moments remain A=B=11/2. The nonnegative product (v−2u+6)(5u+11−2v) has expectation 66−10A−2B. Generate the full new dictionary, retain every point on either rail, and test (2.1) there with A=B=11/2.",
    "progress_signal": "An algebraic Farkas certificate on the rail contacts proves L_S<11/2 without scaling: equality forces all positive mass onto those contacts. A feasible law proves Σ for this instance. Treat the other endpoint extensions and trims as parameter variants, not independent leads."
  },
  {
    "idea": "Compare dictionaries before and after a cut that preserves every design. Start at ρ=3 with P={u≥−3, −4≤v≤3, u+v≤1} and P′=P∩{u/2+v/8≤1}.",
    "why": "A discrepancy in either direction is decisive, and no unrestricted optimizer is needed. For the reversible generator defined by (2.1), the conditional mean at time log 2 is (u/2,v/8). It lies in P, so every positive-mass site already satisfies the cut even though the cut replaces a dictionary-generating vertex.",
    "compute": "Generate both exact dictionaries and solve the moment LP on their union, which lies in P. Test its positive upper-frontier vertices against each individual dictionary by simultaneous A≥a, B≥b feasibility. The union can reveal a gain even if the two individual frontiers coincide. If needed, use the same test for cuts zu+z³v≤1 at z=2/3 and 3/4.",
    "progress_signal": "Keep a union design attaining (a,b) and a losing-dictionary dual w₁A+w₂B≤C<w₁a+w₂b with w≥0. The design is feasible in the cut polygon by the conditional-mean argument. Scaling v by √(a/b) gives score a and dictionary upper bound C/(w₁+w₂b/a)<a. This same certificate converts the positive-pair separations below into capacity gaps."
  },
  {
    "idea": "Test the explicit bent-tail Hahn path. At ρ=4 use P={max(|u|−5/4,3|u|−9/4)≤v≤693/800}.",
    "why": "This is the cheapest new planted-path test: all masses, cables and target moments are rational, and only one dictionary LP remains. Bending the tail is distinct from the common dilations excluded by the log.",
    "compute": "Use centre (0,−5/4) and reflected arms through (1/2,−3/4), (31/32,21/32), (33/32,693/800). In units of 1/2117 the centre mass is 297, the arm masses are 330,330,250, and successive cables are 1485,1232,4125. Check (2.1), then test the full algebraic dictionary for A≥168465/270976 and B≥956637/1354880 simultaneously.",
    "progress_signal": "Infeasibility with an exact dual certifies the scaled counterexample. A feasible dictionary law discards this seed; the tail extending past usable dictionary abscissae is not itself a separation."
  },
  {
    "idea": "Test nesting of dictionary frontiers when a quadrilateral grows and its rate falls. Use Pₜ={−7u−3v≤42, −u−2v≤6+t, 5u−3v≤9, v≤7}, ρₜ=8−4t, first at t=1/8.",
    "why": "Every old attainable pair survives, but the former vertices (−6,0) and (0,−3) lose their ability to generate leaf roots. Unlike an arbitrary enlargement, this supplies specific competitors on the reported frontier.",
    "compute": "First recover exact primal designs at t=0 for (1001376/91595,4725/2617) and (581472/52115,2070/1489); the reported unrestricted bounds are not needed. Transport the cables by reset interpolation with θ=(ρₜ−1)/7. Test each transported pair for domination on the entire new dictionary.",
    "progress_signal": "One verified old primal and one new infeasibility dual suffice. If both pairs survive at 1/8, isolate root transitions and test the same nesting condition over 0<t≤1/4 rather than inferring failure from a disappearing root."
  },
  {
    "idea": "Slide a two-leaf star along a clipped apex. At ρ=3 take P={v≥−2, v≤1+u, v≤1−u/2, v≤7/8+u/5} and hub H=(z,7/8+z/5), −5/32≤z≤5/28.",
    "why": "A single algebraic parameter explores moving sites on three different sides. The unrestricted triangle theorem does not settle the clipped polygon, and the two leaves do not share the rail responsible for the earlier affine-mixture fallback.",
    "compute": "Continue the roots of K_H on the two slants from z=0, where the leaves are (−23/16,−7/16) and (23/8,−7/16). Use barycentric masses of 0; if X−H=tΛX with t>0, set J_XH=p_X/t. Compute the full dictionary frontier once, then use real-root isolation to test each nonnegative supporting inequality along the positive, on-segment star branch.",
    "progress_signal": "An algebraic z with strict facet violation gives the star and the separating dictionary dual. At z=0 the moments must reproduce (529/192,49/128), an exact check on the branch rather than evidence of a gap."
  },
  {
    "idea": "Measure the first dictionary slope at a sharp Hahn frontier point. Start with the five-knot polygon at ρ=4: −2≤u≤2, upper side v=4+u/4, lower boundary joining (k,2k²−5) for integers −2≤k≤2.",
    "why": "The anchor (A₀,B₀)=(5/2,45/4) is exact. The parabola bounds A≤A₀; at equality only knots carry mass, and the quartic jump identity gives 25−2B≥A. The nearest-neighbour path attains equality. Thus one LP measures exactly what an off-dictionary perturbation must beat.",
    "compute": "On the full dictionary maximize Σpᵢ(vᵢ²−B₀) under homogeneous balance and Σpᵢ(A₀−uᵢ²)=1, obtaining slope R. On each flank of a path through (0,−5), independently put the neighbour at (±y,6y−9) and the leaf at (±r,r(9−6y)/(3r−4y)), with 1≤y≤5/4, y<r≤2 and 3r>4y. Solve adjacent drift rates and detailed-balance masses. Test containment, positivity and B−B₀>R(A₀−A) by real algebraic feasibility.",
    "progress_signal": "A strict solution and the LP dual certify separation. This small instance consolidates the raised-cap slope proposals; for a larger one-parameter version, the symmetric knots (k,2k²−39), |k|≤6, capped at (±6,34), give the concrete dictionary-slope threshold 2239/54."
  },
  {
    "idea": "Test the identically-zero leaf rule on a vertical side. At ρ=2 take P=conv{(−2,−2),(0,−1),(1,0),(2,2),(2,4),(−2,1)} and add x=(2,z), first at z=3.",
    "why": "For h=(1,0), K_h vanishes identically on this side, so it contributes only endpoints. There is also a useful rejection criterion: if Dₓ=ΣⱼJₓⱼ≤2pₓ, barycentric splitting onto the endpoints preserves A and cannot decrease B. A useful missing site must carry more incident conductance.",
    "compute": "Compare the upper frontier of S∪{x} with that of S exactly. If z=3 gives no gain, allow 2<z<4 and impose pₓ>0, Dₓ>2pₓ when testing strict violation of each dictionary facet. Only one site coordinate is variable.",
    "progress_signal": "A violating design and a full-dictionary facet dual certify a gap. Dₓ>2pₓ alone is only a filter; a design satisfying it can still be dominated."
  },
  {
    "idea": "Probe both sides of an exact fast-rate root collision with prescribed vertical mates. Let fₐ interpolate (−1,2/3),(a,1),(1,2/3), set z=1/3, w=ρz/(ρ−2)+k/ρ², and use P={−1≤u≤1, −f_w(u)≤v≤f_z(u)}.",
    "why": "K_(z,1)(w,−1)=−(ρ−2)k/ρ², so k=−1,0,1 bracket a known collision exactly. Unlike a generic side mesh, the two nonvertex candidates are specified by the same geometry that causes the transition.",
    "compute": "Start at ρ=16. For each k, form T=S∪{(z,−f_w(z)),(w,f_z(w))}, compute its positive upper-frontier vertices, and test each for simultaneous domination on S. Repeat at 32 and 64 only if needed.",
    "progress_signal": "An augmented primal and a dictionary separation dual are decisive. Domination of every augmented frontier vertex excludes the whole two-mate enlargement at that parameter, including all mixtures."
  },
  {
    "idea": "Test finite-rate corrections to three necessary limiting columns. Use |u|≤5/4, −f(u)≤v≤h(u), with h=min(1,5−4|u|) and f=min((7+3u)/4,(9−5u)/4).",
    "why": "The bound fh≤2−u² has equality only at −1,1/4,1. Centered column weights 7/20,2/5,1/4 there give (5/8,11/8); all three columns are needed for the balanced limiting optimum. This offers a more constrained target than a general high-rate screen, at higher computational cost.",
    "compute": "Start at ρ=16 and compute the full dictionary value for min(A,5B/11). Test the unshifted six endpoints first: full reset at rate 1 plus within-column reset at rate ρ−1 realizes the conditionally centered law. Then hold the three vertex endpoints fixed and shift the other three along their sides by dᵢ/ρ in abscissa, |dᵢ|≤16. Test strict improvement using exact polynomial balance and containment.",
    "progress_signal": "Return algebraic shifts, masses and cables beating the exact scaled dictionary dual. The inequality for fh certifies the limiting contacts only; it is not a finite-rate separation."
  },
  {
    "idea": "Search movable four-site laws just above a certified three-site cutoff. Take P=conv{(−5/4,3/4),(5/4,3/4),(0,−4/3),(−1,−1),(1,1)} and ρ=17/6.",
    "why": "The ellipse 7u²+9v²≤16 confines any score-1 law to the five vertices. The identity E[u(v−3/4)]=0 then removes the last two, and the remaining triangle requires a negative cable above 25/9. This identifies a real transition, but not a known unrestricted optimizer, so it ranks below the planted tests.",
    "compute": "Compute L_S exactly. Fix two distinct sites at vertices and slide two others on sides, enumerating the choices. Impose positive masses, normalization, Eu=Ev=Euv=0 and A>L_S, B>L_S. Test q≥0 and nonnegativity of Jᵢⱼ=pᵢpⱼ[q+(q−1)uᵢuⱼ/A+(q−ρ)vᵢvⱼ/B]. On four distinct positive-mass sites this kernel is exhaustive because the orthogonal complement of {1,u,v} is one-dimensional.",
    "progress_signal": "An algebraic four-site law beating the full-dictionary dual is a counterexample without rescaling. Infeasibility excludes only the specified two-fixed, two-sliding search, not all four-site designs."
  }
]
