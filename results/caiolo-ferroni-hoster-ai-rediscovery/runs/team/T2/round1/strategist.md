[
  {
    "id": "H1",
    "idea": "Test rank-5 and rank-6 paving matroids with one large hyperplane of size h, m circuit-hyperplanes of size r, and all remaining hyperplanes of size r-1.",
    "why": "Write H*(x)=(1+x)^(r-1)g(x/(1+x)^2). Gamma-positivity rules out positive zeros. Ranks 5 and 6 are the first where failure is possible: for g(t)=a+bt+ct^2, the exact obstruction is D=b^2-4ac<0. The nonmatroid example in Remark 7.4 has g=4+19t+23t^2 and D=-7. Varying hyperplane sizes changes the same flag counts that determine D.",
    "compute": "Sweep r in {5,6} and r<h<n<=60. There are L=binom(n,r-1)-binom(h,r-1)-rm ordinary hyperplanes. For a flag through a hyperplane with largest lower rank j (0 if none), the number of choices of hyperplane and j-set is binom(h,j)+m*binom(r,j)+L*binom(r-1,j). All lower chains are Boolean. Compute flag h by inclusion-exclusion and g by Theorem 4.9. Its coefficients are affine in m, so minimize the quadratic D over integers m>=0 with L>=0 using endpoints and the integers nearest any interior vertex.",
    "progress_signal": "A nonnegative minimum excludes every realization for that (r,n,h). If D<0, realize the inventory before claiming a hit: take the large block B={0,...,h-1} in Z/n and try m distinct r-sets of one sum residue modulo n, each meeting B in at most r-2 points. Such blocks meet pairwise in at most r-2 points. Report the blocks, the exact H*, and D; the bases are the r-sets contained in no block."
  },
  {
    "id": "H2",
    "idea": "In projective geometry over GF(q), delete the points of a coordinate subspace S except for those in a smaller coordinate subspace T. The tuple (q,r,dim S,dim T), using vector dimensions, specifies the matroid.",
    "why": "For full projective geometry at fixed rank, H*(x)/H*(0) tends to (1+x)^(r-1) as q grows: full flags dominate flags missing a rank. The limiting root is multiple. Removing the points in S but not T changes flag counts differently for flats inside T and flats crossing S, giving a controlled test of how those roots split at finite q.",
    "compute": "Test 5<=r<=16, q in {2,3,4,5,8,16}, and 0<=dim T<dim S<r. Encode a subspace W by (c,b,a), where c=dim(W∩T), c+b=dim(W∩S), and c+b+a=dim W. Exactly the subspaces with a>0 or a=b=0 are spanned by surviving points. Inside W, the number of subflats of valid type (i,j,k) is [c choose i]_q [b choose j]_q [a choose k]_q q^((c-i)j+(c+b-i-j)k), with Gaussian binomials. Use these multiplicities in Propositions 4.6–4.7 to compute F* and then H*. One table per q covers all dimension choices.",
    "progress_signal": "For g=gamma(H*), form Q=g/gcd(g,g'). A Sturm variation difference V(-infinity)-V(0)<deg Q certifies a nonreal zero, since g has no nonnegative zero. Return the four parameters, exact H*, and the two variation counts. A passing grid is evidence for the conjecture in this family, not a proof."
  },
  {
    "id": "H3",
    "idea": "Test graphic matroids with a direct edge e=uv and internally disjoint u-v paths of lengths (2,a,b) or (2,2,a,b). These have fixed corank but increasing rank and unequal circuit sizes.",
    "why": "Contracting e gives a direct sum of circuit matroids; deleting e leaves circuits consisting of pairs of whole paths. Theorem 6.6 adds contributions from these different minors. Real-rootedness of the summands alone does not protect the sum.",
    "compute": "Sweep 3<=a<=6 and a<=b<=12. Treat e as a path of length 1. For path lengths L_i and selected edge counts v_i, let c count the complete paths; the rank is sum(v_i)-max(0,c-1). Keep v as a flat exactly when incrementing any unsaturated coordinate raises rank. A valid lower type w<=v has multiplicity product_i binom(v_i,w_i). Use these counts in Propositions 4.6–4.7 for the graph and its two e-minors. Also test H*(M delete e)+lambda*(1+x)H*(M contract e) for lambda in {1/4,1,4} to diagnose the proposed interlacing failure.",
    "progress_signal": "Path lengths, the exact H* of the graph or a specified minor, and a Sturm count on its square-free part showing fewer real roots than its degree certify a hit. If only a weighted mixture has nonreal roots, that rules out a common interlacer for the two deletion summands; it is not a counterexample to Conjecture 7.3."
  }
]
