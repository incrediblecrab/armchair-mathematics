SUCCESS: 1 epochs, 6 sandbox runs.

LOG:
The deleted-matching report supplies an exact counterexample to both assertions: take K16 minus a perfect matching, of type (2,2,2,2,2,2,2,2). For its degree-15 Ehrhart polynomial H, the real polynomial F(y)=iH(-1/2+iy) violates (F')²−FF''≥0 at y=5/8. This single rational sign, not a numerical root plot, is the decisive certificate. The report also counts exactly 11 of 15 roots on R by Sturm's theorem, but that count is unnecessary. The same parent defeats (ii): deleting from a largest part gives the legal child (2,2,2,2,2,2,2,1), and Definition 2.2 requires the parent itself to have all roots on R.

The broader deleted-matching scan reports four roots off R for K_N minus r disjoint edges at (N,r)=(16,8), (32,11–16), (33,13–16), (64,15–32), and (65,17–32); none for N=17 or the other tested r. These are corroborating cases, not needed for the conclusion.

Two targeted searches gave exact negative results. For all 99 bipartite graphs with 4≤a≤36 and b−a in {1,3,5}, writing H(s)=Q((2s+1)²) gave exactly deg Q distinct negative roots by Sturm counts (totals 660, 693, 726 respectively). Thus all roots were simple and on R; no midpoint collision occurred there. All 84 legal tripartite deletions (b,m,m)→(b−1,m,m), 3≤m≤14 and m≤b≤m+6, strictly interlaced by rational root isolation. Even the smallest parent-minus-child outer-root gap exceeded 12865/32768. Neither search warrants extrapolation to many small parts.

Independent verification should focus on the single 16-vertex graph: reconstruct H from the lattice counts below and evaluate the derivative certificate in exact arithmetic. This checks both the graph-to-polynomial step and the off-line-root conclusion without reproducing any parameter scan.
