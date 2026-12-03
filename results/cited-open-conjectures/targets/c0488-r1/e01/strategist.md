[
  {
    "idea": "Search for finite cubic intersections in P^4 whose points come from several torus orbits, including orbits on coordinate faces.",
    "why": "On a cyclic orbit, distinct cubic monomials can represent the same character. Each collision gives a vanishing cubic. The resulting equations can retain more points than the original orbit, so counting only that orbit could miss a counterexample.",
    "compute": "Over C, take n in {24,30,36} and A=(0,1,a,b,c) with 2≤a<b<c<n. Start with the n points [ζ^(kA_i)] for ζ a primitive n-th root. Group cubic monomials x^u by A·u mod n. Differences within groups span W, with r=35−number of groups. Test each nonempty coordinate support T. If a group contains both a monomial supported in T and one not supported in T, that stratum is empty. Otherwise form the lattice of exponent differences of surviving monomials within groups. Rank below |T|−1 means positive dimension; at full rank, Smith normal form gives the exact point count as the lattice index in the zero-sum lattice on T.",
    "progress_signal": "For a finite base locus, sum the indices over nonempty strata and compare with H'_(r−3)(3,4), computed by sorting the paper's filtered tuples. A strict excess certifies a counterexample with just A, n, the tuple, and the stratum indices; a rank-deficient nonempty stratum disqualifies the candidate."
  },
  {
    "idea": "Search for characteristic-three rank drops on unions of unipotent orbits in projective space.",
    "why": "Quartic evaluations on highly incident ternary point sets can be dependent. Unlike a generic finite-field point search, this one guarantees that no positive-dimensional component is invisible to the rational-point count: every quartic kernel contains all x_i^3 x_j−x_i x_j^3, whose common geometric zeros are exactly P^m(F_3).",
    "compute": "Use d=4. In P^3 take U=I+(J_2⊕J_2); in P^4 take U=I+J_5, with J_k a nilpotent Jordan block. These actions have 16 and 17 point orbits respectively. Enumerate all orbit unions Y by depth-first search, maintaining a row basis over F_3 of the quartic evaluation matrix E_Y. Set W=ker E_Y and r=binom(m+4,4)−rank E_Y. For a promising union, count every normalized projective point whose evaluation row belongs to the row span of E_Y; this gives exactly |V(W)| over the algebraic closure.",
    "progress_signal": "An orbit mask, row-reduced basis, closure count, and filtered lex tuple certify any strict excess over H'_(r−m+1)(4,m). Exhaustion without an excess rules out both specified orbit-union families, not characteristic three in general."
  },
  {
    "idea": "Work backwards from a small determinantal residual Y with many quartic dependencies, rather than searching directly for a large intersection.",
    "why": "There is a sharp target: in a reduced intersection X of four cubics in P^4, let n=|Y| for Y⊆X. Complete-intersection duality gives dim I(X−Y)_3=4+n−h_Y(4). Thus n≤35 and n−h_Y(4)≥5 would leave at least 46 points on nine independent cubics, whereas the sixth filtered tuple (1,2,0,0,0) gives H'_6(3,4)=45.",
    "compute": "Try Y defined by maximal minors of a t×(t+3) matrix in P^4, t=2 or 3, with entry degrees a_i+b_j for sorted a_i in {0,1} and b_j in {1,2,3}. For expected codimension four, screen degree profiles by the Eagon–Northcott Hilbert series before computing any points. For d=3,4, test r=4+n−h_Y(3d−5) and d^4−n>H'_(r−3)(d,4). Only for surviving profiles, specialize the matrix over F_101 and choose four degree-d forms in I(Y).",
    "progress_signal": "A numerical Hilbert-series hit is not a certificate. Retain the explicit matrix and four forms only if saturation and Jacobian checks certify reduced Y and reduced X of lengths n and d^4. Compute the residual ideal I(X):I(Y) and its degree-d kernel. Its base locus is finite because it contains the four defining equations of X, and it contains all d^4−n distinct residual points."
  }
]
