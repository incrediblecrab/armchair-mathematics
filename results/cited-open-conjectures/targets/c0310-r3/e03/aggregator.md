[
  {
    "idea": "Sweep one, two, or three missing columns in one batch. At (r,d)=(12,0) and (12,32), take I=(0,...,r−1) and every r-column subset J of d+{0,...,r+2}; then extend to (16,64).",
    "why": "Best coverage per elimination: each rank-12 batch tests 455 minors and includes the proposed middle-hole and separated-three-hole cases. It varies gap placement systematically rather than selecting by cancellation, which the log found unreliable.",
    "compute": "Write f_n(t)=∏_{h=1}^n(h+(n+1−h)t), H=det[f_{i+j}(t)], and D=ΣI+ΣJ. Split the full moment block as [A|C], with A its first r columns. Compute det(A) and A⁻¹C once. Each H is det(A) times the selected minor of [Id|A⁻¹C], which expands along identity columns to a signed determinant of order at most 3. Work over rational series truncated through the largest required floor(D/2); det A(0)=∏_{j=0}^{r−1}j!(d+j)! is nonzero.",
    "progress_signal": "For r=12,d=32, deleting offsets 2,6,10 gives D=537: degrees 0 through 268 decide this minor. Here and below, the certificate is (I,J,k,[t^k]H) with a negative integer value, exactly the coefficient of a^(D−k)b^k. A nonnegative sweep establishes only its tested range; the logged evidence still favors positivity."
  },
  {
    "idea": "Test paired columns, starting with the inexpensive rank-5 target I=(0,...,4), J=(110,111,118,119,126), k=11. Then test full interiors for six pairs (d+jg,d+jg+1), j=0,...,5, at (d,g)=(6,8) and (16,16), with I=(0,...,11).",
    "why": "The rank-5 target has a specific negative contribution at the proposed degree and needs only 12 series terms to decide whether it survives. The two rank-12 targets merge the shifted and transposed paired-column proposals and test five repeated large gaps.",
    "compute": "For the cheap sweep use J=(d,d+1,d+m,d+m+1,d+2m), d=(m+2)L, m≥4 and odd L≥9. Compute the defining products and the rank-5 determinant in Z[t]/(t^(L+1)); even the 120-term determinant expansion suffices. For the rank-12 cases retain degrees through 192 and 372 respectively, using exact elimination over truncated rational series. The leading pivots exist: at t=0 each leading determinant is a positive column-factorial product times a Vandermonde in the column indices.",
    "progress_signal": "At (m,L)=(8,11), read [t^11]H itself, the coefficient of a^583 b^11. A negative transfer term alone does not count. For the six-pair cases, reflection completes the full coefficient check."
  },
  {
    "idea": "Keep a consecutive prefix and vary only the last two or three columns. Start with I=(0,...,10), J=(0,...,8,41,42), then try I=(0,...,15), J=(0,...,12,29,46,63).",
    "why": "All adjacent remote-pair proposals have the same shape after reparameterization. The three-tail proposal uses the same reduction. A long gap changes the moments needed but not the size of the final determinant.",
    "compute": "For b=2 or 3 remote columns, partition the moment matrix as [[A,V],[U,W]], with A the leading (r−b)-square block. Cache det(A) and UA⁻¹ at fixed rank and precision, then compute H=det(A)det(W−UA⁻¹V). For an adjacent remote pair L,L+1, only f_L through f_(L+r) are needed anew. The factorial-moment constant term makes A invertible over truncated rational series.",
    "progress_signal": "Check all degrees through 87 for the first target and 168 for the second. Reporting the minimum coefficient and its index decides each target without relying on signs of production-matrix or path weights."
  },
  {
    "idea": "Sweep arithmetic-progression columns with consecutive rows, optionally deleting one grid point. Start with rank 3 and J=(32,64,96), then rank 11 and J={0,2,...,22} minus {10}. Next test rank 12, shift 32, strides 2 and 3; reserve rank 11, shift 121, stride 3 for last.",
    "why": "This merges the stride-two, stride-three, and punctured-grid proposals. The first two targets have degrees only 195 and 177. The last has degree 1551, so it is substantially costlier without stronger evidence of a negative coefficient.",
    "compute": "Use symmetry-reduced integer interpolation. Write D=2M+e with e=0 or 1. At z=0,...,M evaluate the homogeneous minor at (a,b)=(z+1,z) using entries ∏_{h=1}^n((n+1)z+h). Divide by (2z+1)^e and interpolate Q at z(z+1). Symmetry and homogeneity give H(t)=(1+t)^e Σ_j [x^j]Q(x) t^j(1−t)^(2M−2j). For a punctured grid, all deletions can share the maximal cofactors of one rectangular block at each node.",
    "progress_signal": "The rank-11 puncture decides [a^89 b^88] and every off-center coefficient from the same interpolant. The rank-12 stride-two case needs 292 nodes for its entire interior. Inspect the expanded H, not the signs of Q."
  },
  {
    "idea": "Retain the doubly spaced rank-5 grid as a lower-priority independent check: I=(0,q,2q,3q,4q), J=(qd−1,q(d+1)−1,...,q(d+4)−1), starting at (q,d)=(3,32).",
    "why": "It is exact and cheap per determinant, but less informative than a consecutive-row sweep: by the logged Littlewood–Richardson reduction, a negative coefficient here would already force one in a consecutive-row minor.",
    "compute": "The starting degree is 535. Use the same symmetry-reduced interpolation with 268 integer determinants of order 5, or compute the defining determinant directly modulo t^268. Neither route requires a Touchard transform.",
    "progress_signal": "Read [t^267]H for the proposed a^268 b^267 target and inspect the other recovered coefficients at no additional determinant cost. Numerical positivity at the interpolation nodes does not decide their signs."
  }
]
