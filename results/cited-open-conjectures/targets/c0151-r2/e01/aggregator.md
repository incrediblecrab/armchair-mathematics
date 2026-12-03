[
  {
    "idea": "Search reflection-symmetric independent blow-ups of C₇² first.",
    "why": "No proposed parameter certifies a violation. This is the cheapest surviving search: three rational weight ratios, a quartic, and a cubic. Unlike ordinary C₇ blow-ups, these graphs contain triangles. Their clique number is exactly 3 because the forbidden bag pairs form a 7-cycle.",
    "compute": "Give bags 0, ±1, ±2, ±3 sizes a,b,c,d respectively; n=a+2(b+c+d). The reflection blocks are E=[[0,2b,2c,0],[a,b,c,d],[a,b,0,2d],[0,b,2c,d]] and O=[[-b,c,d],[b,0,0],[b,0,-d]]. All other eigenvalues are zero. Normalize a=1, search positive rational b,c,d, and clear denominators. Skip 27·2m≤16n²: the graph is 4-colorable, so Ando–Lin gives s⁺≤3·2m/4.",
    "progress_signal": "Return an integer tuple and rational isolating intervals for the positive roots of both characteristic polynomials, with multiplicities. Lower endpoints L satisfying 9ΣL²>4n² certify falsity. Approaching equality by concentrating weight on three consecutive bags does not."
  },
  {
    "idea": "Search nonuniform Godsil–McKay switches of the 4×4 rook graph.",
    "why": "The switch preserves the entire spectrum while lowering the clique number from 4 to 3. This directly targets the gap needed for a counterexample, at the cost of a degree-16 determinant and twelve free weight ratios.",
    "compute": "Give the four diagonal cells common size d and the off-diagonal cells arbitrary positive integer sizes. Switch each off-diagonal cell (i,j) from diagonal neighbors i,j to the other two. An off-diagonal row triangle survives, but no diagonal vertex sees an entire row or column triangle, so ω=3. With R the unswitched rook adjacency and W the diagonal size matrix, isolate the seven positive roots of det(xI−RW), counting multiplicity; n=tr(W). Start with three heavy off-diagonal cells in one row and vary their sizes independently. The same 4-color screen applies: the diagonal and the three nonzero cyclic offsets are independent sets.",
    "progress_signal": "A weight matrix and certified positive-root lower bounds with 9ΣL²>4n² suffice. For an entire-family decision, normalize tr(W)=1 and test strict feasibility over the reals using the ordered characteristic roots. A strictly violating real weight vector has a rational violating neighbor."
  },
  {
    "idea": "Use a two-block bound to prune the searches and discharge the joined-C₇ and cube-square proposals.",
    "why": "This gives exact exclusions rather than additional parameter sweeps. Write S(G)=√s⁺. For a partition into G₁,G₂ with e crossing edges, S(G)≤S(M), where M=[[S(G₁),√e],[√e,S(G₂)]] and S(M) uses the positive eigenvalues of M.",
    "compute": "Use S(A)=max tr(AX) over positive semidefinite X of Frobenius norm at most 1. The matrix of Frobenius norms of the four blocks of X is itself positive semidefinite: writing X=VVᵀ, the required inequality ||X₁₂||²_F≤||X₁₁||_F||X₂₂||_F is Cauchy–Schwarz. For a join, e=n₁n₂. If both sides satisfy (3), replacing the diagonal of M by nᵢ(1−1/ωᵢ) gives the quotient of a complete multipartite graph with ωᵢ equal parts on side i, after common scaling. Thus joins preserve (3). Every triangle-free graph satisfies it: tr(A³)=0 gives s⁻≥λ₁², hence s⁺≤2m−(2m/n)²≤n²/4.",
    "progress_signal": "Drop both the plain and joined C₇ searches and the folded odd cubes. For the cube square put c=d/(d+1) and split into the radius-one ball, layer 2, and the rest. Pieces satisfying Sᵢ≤cnᵢ can be merged whenever crossing density is at most c², by the same block bound. For d≥6 the ball attains its bound; the other two internal densities 2mᵢ/nᵢ² are at most 2(d−2)/binom(d,2) and binom(d+1,2)/(2^d−1−d−binom(d,2)). Cross densities are at most max(3/(d+1),6/binom(d,2)). All are ≤c². For d=4 the pieces are two blown-up 5-cliques and a blown-up K₂,₂,₂, with cross densities at most 3/5<16/25."
  },
  {
    "idea": "Discharge all proposed Mycielski variants with one hub-density test.",
    "why": "Neither extra shadow layers nor the proposed paired-label shadow edges require polynomial root searches. Removing the hub leaves an r-colorable graph; retaining it gives an (r+1)-colorable graph.",
    "compute": "Normalize n=1, put g=(r−1)/r, let y be the last shadow layer's mass and z the hub mass. The hub cut has yz edges in normalized units. If y≤g², the two-block bound with diagonal entries g(1−z),0 gives S≤g. Otherwise put x=1−y−z. Normalized density 2m/n² is at most gx²+2y(gx+z) for ordinary layers, and equals g(1−z)²−y²/r+2zy for paired-label shadows. Both expressions are convex in z, so only z=0 and z=1−y need checking.",
    "progress_signal": "For ordinary layers the endpoint bounds are g(1−y²) and 1/2; for paired shadows they are g−y²/r and r/(r+2). All are ≤g(1−1/r²) when y>g², for r≥3 in the ordinary case and r≥4 in the paired case. Ando–Lin multiplies this density bound by at most r/(r+1), giving s⁺/n²≤g² exactly. The ordinary r=2 case is triangle-free."
  },
  {
    "idea": "Rule out both cyclic Ramanujan-complement proposals by bounding their Fourier blocks.",
    "why": "Neither cyclotomic root isolation nor a max-plus clique search is needed. The nonconstant modes have too little positive squared energy.",
    "compute": "For the five-periodic cells, each proposed H(z) has trace W and squared Frobenius norm W². Its negative squared energy N is at most 9W²/25: if N>0 there are at most four positive roots, so (W+√N)²≤4(W²−N). For the binary-shift lifts, each nonconstant adjacency block is bounded above in semidefinite order by its off-diagonal part, whose positive squared energy is ||C||²_F=pq≤b²/4.",
    "progress_signal": "In the five-periodic case ω=⌊5t/3⌋≥3t/2, and s⁺/W²≤(t−1)²+9(t−1)/25<(t−2/3)². In a nonconstant binary matrix some row or column is mixed; the three corresponding types induce C₃ₜ in the uncomplemented lift, so ω≥⌊3t/2⌋≥4t/3. Thus s⁺/b²≤(t−1)²+(t−1)/4<(t−3/4)². A constant shift gives multipartite equality."
  },
  {
    "idea": "Finish the generalized Paley family with the proposed greedy bound alone.",
    "why": "The least-eigenvalue recurrence already guarantees a clique large enough for every q=2ᵃ. The finite-field polynomial absence test can be dropped.",
    "compute": "Put h=q/(q+1), n=q⁸. With the proposed degree k and least eigenvalue b, (k−b)/n≥h and |b|/(1−h)=q⁴+q. Iterating the common-neighbor recurrence gives uᵢ≥nhⁱ−q⁴−q. Since (1+1/q)^q<3 and h≥2/3, h^(2q+1)>2/27, while 2q⁸/27>q⁴+q for q≥2.",
    "progress_signal": "Hence u₂q₊₁>0, certifying ω≥2q+2. Already s⁺≤nk<n²h<n²(1−1/(2q+2))². This and the other exact exclusions favor (3), but do not prove it for either surviving family or for all graphs."
  }
]
