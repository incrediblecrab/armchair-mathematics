[
  {
    "id": "H1",
    "idea": "Thin selected fibers in the two-pencil construction. In F_q² ⊕ F_q³ take columns (u,v) above O=(0,0,1) and every v=(1,b,c) with b nonzero. Normally u ranges over F_q². At O, P=(1,1,0), and Q independently restrict u to the full space, either coordinate line, or {0}. Compare Q=(1,1,1) with Q=(1,-1,0).",
    "why": "Each constant-b row together with O still spans a rank-4 flat, but two such flats intersect precisely in the O-fiber. Thinning O drops their intersection rank from 3 to 2 or 1. Thinning P and Q then changes planes inside the same hyperplane or inside different ones. This tests whether the rank-(2,4) flag statistic controlling the quadratic gamma coefficient can grow out of proportion to the linear coefficient.",
    "compute": "At q=3 scan both Q placements and all 4³ fiber choices. Of the 2,664 ambient subspaces W, retain exactly those spanned by their surviving columns. Count flags by containment and set A=h_1234, B=h_234+h_134+h_124, C=h_24. Compute D=B²−4AC. At q=5 repeat one minimizer of B²/(4AC) from each placement.",
    "progress_signal": "D<0 certifies failure; report the masks and independently recover H*=A(1+x)^4+Bx(1+x)^2+Cx² by Propositions 4.6–4.7. Otherwise the exact minimum ratio and its masks quantify the effect of thinning. A missed separator alone is not a failure."
  },
  {
    "id": "H2",
    "idea": "Test binary rank-10 matroids on three disjoint triangles, with matching edges between consecutive triangles. Give edge vw the column (e_v+e_w,g_vw), where g_vw lies in F_2². Prescribe the three triangle gain sums, in order, to be (1,0), (0,1), and (1,1).",
    "why": "The nine triangle edges form a circuit although the union of any two triangles is independent: only the sum of all three gains vanishes. Changing the matching-edge gains varies which shorter cycles are dependent while preserving this three-way dependence. Pairwise defect corrections cannot detect the nine-edge circuit.",
    "compute": "Number each triangle's vertices 0,1,2. Give edges 01 and 12 on each level and both vertical edges at vertex 0 gain zero; these form a spanning tree. Give each closing edge its prescribed triangle gain. Enumerate all 4⁴ assignments on the remaining four vertical edges, reducing by symmetry. For each representative, tabulate binary ranks on 2^15 subsets, extract the flats, and use Propositions 4.6–4.7 to compute H* and its gamma polynomial G of degree at most four.",
    "progress_signal": "For P=G/gcd(G,G'), fewer than deg(P) roots in (−∞,0) by Sturm certifies a nonreal pair: G has nonnegative coefficients and positive constant. Report the four gains, the integer H*, and the Sturm sign variations. Full counts instead exclude all 256 assignments without mistaking a repeated real root for failure."
  },
  {
    "id": "H3",
    "idea": "Couple two Vámos rank patterns through shared blocks C,D rather than making series extensions. On labels I,J,C,D define v_IJ to be 0 on the empty set, 2 on singletons, 3 on pairs except v_IJ(CD)=4, and 4 on larger sets; ignore labels outside those four. Set f=a v_AB+b v_EF. Give each of the six labels i a block of f({i}) elements, with s,t extra elements in C,D respectively. For occupancy vector z use the matroid rank r(z)=min_S(f(S)+sum_{i outside S} z_i), the expansion rank of this integral polymatroid.",
    "why": "A proper flag can visit the deficient block union AB and then ABEF, of ranks 3a and 3(a+b), before reaching rank 4(a+b). Both defects therefore contribute along one flag, and extensions through C or D involve both layers. On A,B,C,D the second layer adds only a modular function, so the first layer's Ingleton violation survives: these are genuinely nonrepresentable tests.",
    "compute": "Take (a,b)=(1,1),(1,2) and s,t in {0,1,2}. A profile z is flat exactly when every increment in an unfilled block raises its rank. Inside a fixed flat of profile y, a flat profile z≤y occurs with multiplicity product_i binom(y_i,z_i). Use these counts in Propositions 4.6–4.7 to compute H* at ranks 8 and 12; even the largest case has only 18,225 profiles. Sturm-test the square-free part of each gamma polynomial.",
    "progress_signal": "A parameter tuple, its full integer H*, and a square-free real-root count below the degree certify failure. If the grid passes, rational cuts with provably alternating signs for all s,t≥0 at either fixed (a,b) would exclude an infinite nonrepresentable family. The existing exact evidence favors the conjecture."
  }
]
