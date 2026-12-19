[
  {
    "idea": "Look just below a rate where a useful dictionary leaf disappears. In coordinates before applying T(u,v)=(u,4v/5), take the triangle with vertices h=(-1/8,-1/4), (l,l+1), and (15/8,23/8). Test l in {-15/16,-3/4,-9/16} and ρ=2−2^(−j) for j=3,6,9.",
    "why": "On the side v=u+1, the discriminant of K_h is (ρ−2)(49ρ−50)/64. At ρ=2 there is a double root x=(-1/2,1/2); just below 2 neither root exists. The design itself survives: at rate 2 use the star with hub h and leaves x and y=(7/100,7/128), then interpolate its conductances with the reset network. Thus the loss of a dictionary point can be tested without guessing a new competitor.",
    "compute": "Take the barycentric weights of 0 in (h,x,y) and set J_zh=p_z z_u/(z_u−h_u) for each leaf. After T, the moments are A=B=7/400. This is optimal: before T, the product (1+u−v)(v−25u/16+7/128) is nonnegative, so Eu=Ev=Euv=0 gives (25/16)Eu²+Ev²≤7/128. Equality confines all mass to those two lines. Recompute the full dictionary at each lower rate, retain its points on the two lines, and test (2.1) with A=B=7/400 exactly.",
    "progress_signal": "An exact Farkas infeasibility certificate for that contact-set LP proves L_S<7/400 by finite-LP attainment. Losing the double root alone does not: another dictionary support might attain the same value."
  },
  {
    "idea": "At a fixed rate, enlarge a rotated square along two parallel supporting lines. This preserves a known optimal design while turning its vertices into side-interior points. Set n=(3/5,4/5), m=(-4/5,3/5), and take the convex hull of the segments n+tm, t∈[−1−a,1+b], and −n+tm, t∈[−1−c,1+d]. Test asymmetric choices a,d∈{0,1/4}, b,c∈{0,1} at ρ=32/7.",
    "why": "The four original sites ±n±m with equal masses have A=B=1. Their conductances J_ij=[1−(ρ−1)v_i v_j]/16 are nonnegative even at 32/7, since the largest distinct-pair product is 7/25. Every enlargement stays in |n·x|≤1, so Euv=0 gives min(A,B)≤E[(n·x)²]≤1. The question is whether the new dictionary can redistribute mass along the two lines while still balancing every site's force.",
    "compute": "Enumerate Definition 8.1 exactly, including all vertex–side roots, then keep the points with |n·x|=1. Any design attaining 1 must live there and have A=B=1. First solve the mass and moment equations alone; if feasible, add all pair conductances and (2.1). Zero-mass relays outside the contact set need not be included because they can be eliminated.",
    "progress_signal": "Moment feasibility followed by an exact force-balance infeasibility certificate isolates a failure caused by the conductances. Infeasibility already at the moment step also suffices: the original four-site design still attains 1."
  },
  {
    "idea": "Test whether an interior Hahn path beats the boundary dictionary on a polygon with unevenly spaced parabolic tangents. At ρ=4 use v≤1 and v≥4au−2a²−1 for a∈{−1,−1/2,1/4,1}; also shift either interior knot by ±1/8.",
    "why": "Each polygon contains the entire arc v=2u²−1, so there are explicit finite paths approaching 1/2. Unlike the first two tests, this one does not require attaining a moment ceiling or identifying its contact set. The uneven tangent spacing also leaves room to dilate a particular finite path past its on-arc value.",
    "compute": "For n=3,…,24 take the Section 3 Hahn path with u_i=(2i−n)/√(n(n+1)), v_i=2u_i²−1. For polygon inequalities g·x≤b, its largest common dilation is d=min b/(g·x_i) over positive denominators. The scaled design scores exactly d²(1/2−1/[n(n+1)]). To bound L_S, verify a finite dual on the full dictionary: 0≤α≤1, (U_i−U_j)·(x_i−x_j)≥0 for every pair, and αu_i²+(1−α)v_i²+Λx_i·U_i≤C for every site. Only signs at explicit algebraic points are needed.",
    "progress_signal": "A verified C strictly below any scaled path score is a counterexample. If C<1/2, no further search is needed: choose any explicit n with 1/[n(n+1)]<1/2−C and use the undilated path."
  }
]
