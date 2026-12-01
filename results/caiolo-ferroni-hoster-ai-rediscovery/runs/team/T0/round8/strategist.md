[
  {
    "id": "H1",
    "idea": "Search rank-five hyperplane replacements on the truncation of N = U(2,3) ⊕ U(2,4) ⊕ M(K₄). The first parent has just 83 candidate blocks and 148 packing constraints.",
    "why": "The two unequal lines and the triangle versus disjoint-edge flats of K₄ let blocks absorb different flag counts even when they absorb the same number of hyperplanes. The previous parent's common separator at −2 therefore needs to be tested, not assumed. The evidence so far favors the conjecture.",
    "compute": "Take each rank-five or rank-six flat H of N as a block replacing all rank-four flats inside it. Impose Σ_{H⊇K} z_H ≤ 1 for every rank-four flat K, with binary z_H. These constraints ensure each independent four-set lies in exactly one resulting hyperplane. Compute the parent gamma polynomial G₀ and each single-block correction Δ_H by Theorem 4.9; they add because a flag uses at most one hyperplane. For G=A+Bt+Ct² with C>0, require G(s)>0 initially at s=−2 and −1/4. Whenever an integral survivor has B²≥4AC, add its exact minimizing cut s=−B/(2C). Repeat for line sizes (3,5) and (4,5) if the first parent is excluded.",
    "progress_signal": "An integral packing with B²−4AC<0 is decisive: publish its blocks and verify H*(x)=A(1+x)⁴+Bx(1+x)²+Cx² independently by Möbius recursion. An exact infeasibility certificate excludes every packing on that parent; a fractional survivor is not a matroid."
  },
  {
    "id": "H2",
    "idea": "Make two four-point circuits appear simultaneously by specializing a cross-ratio in a rank-eight rational tensor configuration, while keeping all three factor matroids fixed.",
    "why": "In each of two tensor slices, four matched columns ordinarily span dimension four but span only three at parameter b=2. A third slice couples them, so the two changes need not act like independent hyperplane corrections. The whole rational parameter line can be tested without sampling.",
    "compute": "Put p(z)=((1,0),(0,1),(1,1),(1,z)), u=p(2), v=p(b), and (w₁,w₂,w₃)=((1,0),(0,1),(1,1)). Take the eight basis columns uᵢ⊗vⱼ⊗wₖ for i,j,k∈{1,2}, plus uᵢ⊗v_{πₖ(i)}⊗wₖ for i=1,…,4 and k=1,2,3. Set π₁=id, π₂=(23), and try π₃=id,(12),(23) separately. Deduplicate columns. Only three columns depend on b, so every 8×8 minor has degree at most three. Interpolate the minors exactly, discard identically zero ones, and collect their rational roots other than 0 and 1. Compute the flat lattice and cubic gamma polynomial at each exceptional value and at one nonexceptional rational value.",
    "progress_signal": "A negative cubic discriminant certifies a nonreal pair; report the permutations, b, and exact H*(x) from the flats. Otherwise, exact root counts cover every rational b≠0,1 in all three families: away from the listed roots the set of bases is constant."
  },
  {
    "id": "H3",
    "idea": "Give a graphic matroid three extra units of rank for dependent edge sets, then test how two large parallel-edge bundles compete for that allowance.",
    "why": "Use K₃,₄ with m copies of edge (1,1) and 2m copies of either (1,2) or (2,2), for m≥4. The adjacent marked edges share two four-cycles; the disjoint ones share only one. After elongation, early flats can distinguish individual copies, but saturated flats must take whole bundles. This changes flags across several ranks, not just at the hyperplanes.",
    "compute": "For graphic rank r_Q use the rank-nine elongation r(X)=min(|X|,r_Q(X)+3). A set of graphic nullity below three is automatically flat; otherwise it is flat exactly when it is a graphic flat. Count flags using subsets of the ten unmarked edges and the two bundle occupancies, with binomial multiplicities. Before saturation a flag can distinguish at most four bundle labels in total: occupancies i,j already contribute at least max(i−1,0)+max(j−1,0) to nullity. After saturation no bundle is partial. Thus every gamma coefficient is polynomial in m of degree at most four. Recover it at m=4,…,8. Use a symbolic Sturm sequence in t, isolating the real zeros of its parameter pivots and checking exceptional integers separately.",
    "progress_signal": "An integer m where the square-free part of G has fewer negative roots than its degree gives an explicit witness; rebuild H*(x) at that m and publish the exact Sturm count. If neither placement fails, the same calculation can certify both families for every integer m≥4, rather than only the five interpolation points."
  }
]
