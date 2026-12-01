[
  {
    "id": "H1",
    "idea": Test the rank-9 2-sum of AG(4,q) and AG(4,s) at their origins, prioritizing s=q² and q=2 with s large.",
    "why": The evidence favors the conjecture, but the Vámos–affine test held one summand fixed. Here the two field sizes independently change the relative numbers of flags through and away from the gluing point. A separator that works on the diagonal need not survive when s grows faster than q.",
    "compute": Take q≤s in {2,3,4,5,8,9,16,25,64}. In the parallel connection, pair flats with matching origin membership; their ranks add, minus one if both contain the origin. After deleting the origin, keep all avoiding pairs and exactly those containing pairs for which at least one side still spans the origin after removal. This handles binary lines without extrapolation. Count flags by dimension and origin membership: an affine b-flat has q^(b−a)·[b choose a]_q affine a-subflats, of which [b choose a]_q contain the origin if the parent does. Treat the empty flat separately. Apply Theorem 4.9 to obtain the exact gamma quartic G.",
    "progress_signal": For a suspect pair, report q,s, the exact H*(x)=(1+x)^8 G(x/(1+x)^2), and square-free Sturm counts. Fewer than eight real zeros counted with multiplicity certifies failure. Otherwise, rational isolating intervals along s=q² and q=2 would show which root gaps persist under imbalance."
  },
  {
    "id": "H2",
    "idea": Test the rank-6 quadratic Veronese matroid with columns (X²,Y²,Z²,XY,XZ,YZ) for [X:Y:Z] in PG(2,q).",
    "why": For q≥4, a smooth conic gives a uniform rank-5 hyperplane, while a split conic gives a rank-5 hyperplane built from two rank-3 flats meeting at a point. These contribute differently to flags of the same ranks. The test is sharp: for G=a+bt+ct², the question is exactly whether b²−4ac can become negative.",
    "compute": For each nonempty rank set S⊆{1,…,5}, put j=max S. Count S-flags inside each conic trace, allowing the last flat to equal the trace. With L=q²+q+1, the trace types and multiplicities are: smooth, U(min(5,q+1),q+1), q⁵−q²; split, two copies of U(3,q+1) joined at their common point, binom(L,2); double line, U(3,q+1), L; conjugate line pair, a singleton, (q⁴−q)/2. Divide the weighted flag sum by (q^(6−j)−1)/(q−1), the number of ambient hyperplanes containing its last flat. Use Theorem 4.9 to compute a,b,c at q=2,3 and symbolically for q≥4.",
    "progress_signal": A prime power with b²−4ac<0 gives an exact certificate together with H*=a(1+x)^5+bx(1+x)^3+cx²(1+x). Conversely, proving the discriminant nonnegative for q≥4 and checking 2,3 excludes the entire family, not just sampled fields."
  },
  {
    "id": "H3",
    "idea": Search duals of simple rank-3 matroids with several long lines. A primal line of size ℓ becomes a circuit of size n−ℓ in rank n−3, so lines of different lengths create nonpaving circuits at different ranks.",
    "why": This search can cover nonrepresentable matroids without enumerating them. Relative to uniform, a subset's dual rank or flat status can change only if its complement contains at least three points on one line and at most one off it. Along a nested chain, all such changes involve the same line: the largest affected complement contains at most two points of any other line. Thus flag counts, and hence G, add the individual line corrections exactly; those corrections need not preserve common root separators.",
    "compute": For n=10,…,14, let B=G(U(n−3,n)). For each 3≤ℓ≤n−3 compute Dℓ=G(Nℓ*)−B, where Nℓ has one ℓ-point line and all other lines are pairs. Only the counts of selected points on and off the line are needed. Enumerate nonnegative profiles mℓ satisfying Σ mℓ·binom(ℓ,2)≤binom(n,2), with at least one line of size ≥4. Test B+Σ mℓDℓ exactly. Only for a failing profile, backtrack for blocks of the prescribed sizes with pairwise intersections of size at most one.",
    "progress_signal": A realized block list specifies the primal matroid: its bases are the triples not contained in any block. Report its dual's exact H* and a multiplicity-weighted Sturm count below n−4. An unrealizable profile is not a counterexample; if every profile passes, all duals in the stated range and line-size bounds are excluded."
  }
]
