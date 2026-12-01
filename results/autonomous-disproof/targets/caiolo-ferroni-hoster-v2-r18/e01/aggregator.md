[
  {
    "idea": "1. Test the rank-seven four-block matroids first. Use blocks A,B,C,D of sizes n,n,m,m ≥ 4, with block ranks f(∅)=0, f(singleton)=3, f(pair)=5 except f(CD)=6, and f(triple)=f(ABCD)=7. Set r(X)=min_J(f(J)+|X∖E_J|), where E_J is the union of the blocks in J.",
    "why": "This searches beyond representable matroids at modest cost. The exceptional pair violates Ingleton's inequality, 25 < 26, and its final rank jump is one rather than two. It therefore changes which flags contribute, not merely their multiplicities.",
    "compute": "Enumerate block counts 0,1,2,full in each coordinate; retain a type if adding one element in any nonfull coordinate raises rank. For block sizes N_i, the number of type-t flats above a fixed type-s flat is Z_st=∏ᵢ binom(N_i−s_i,t_i−s_i) for s≤t. Use this same exact inversion below whenever superflat counts Z are given: for rank jump d set B_st=(−x)^d Z_st and A_st=(−1)^d(1+x+⋯+x^d)Z_st. The definitions give H*=(A⁻¹B)_{bottom,top}, since the twisted kernel is B⁻¹Z(−1), with Z(y)_st=y^d Z_st.",
    "progress_signal": "For this and the other rank-six or rank-seven searches, report the parameters, the integer polynomial G defined by H*=(1+x)^(r−1)G(x/(1+x)²), and its negative quadratic or cubic discriminant. Gamma positivity makes this an exact nonreal-root certificate. Here at most 256 types suffice; fixing m and isolating the discriminant's roots tests all n on that slice."
  },
  {
    "idea": "2. Tune circuit-hyperplane mergers in a rank-six tipless spike. Over F_p(t), take v_i=e_i for i=1,…,5 and v₆=−Σᵢv_i. On each leg use the columns v_i+a e₀ for a∈F_p; on leg six replace slopes j≥k by j+t, using representatives 0,…,p−1 and 0≤k≤p.",
    "why": "This is the most controlled perturbation: k changes exactly N=k p⁴ transversal hyperplanes and leaves all flats of rank at most four unchanged. One quadratic minimization tests every k for a given prime.",
    "compute": "At k=0 the proper types are T_i, one point on each of i≤5 legs, and P_j, all points on j=1,…,4 legs. From T_i to T_j the count is binom(6−i,j−i)p^(j−i); from T_i or P_i to P_j it is binom(6−i,j−i). Invert to obtain G₀=a+bz+cz². Each dependent transversal replaces six Boolean hyperplanes by one U_{5,6} hyperplane. Subtracting their flag contributions gives G=G₀−N(1+52z+136z²).",
    "progress_signal": "Evaluate (b−52N)²−4(a−N)(c−136N) at the admissible integers k nearest its constrained minimum. Its N² coefficient is 2160, so no scan over all k is needed."
  },
  {
    "idea": "3. Combine the rank-six affine slices and rank-six/seven projective pencil restrictions; use the same solver for three deleted pencils.",
    "why": "The affine slices (1,u,t) are the finite-slope case of the single-pencil construction, not a separate search. Every nonempty flat in these families has a full projective upper interval, so matrices of order at most eight handle arbitrarily large fields.",
    "compute": "For prime q and r=6 or 7, project F_q^r onto F_q² and keep points with nonzero image in m selected directions, 2≤m≤q+1. Writing g(a,b) for a Gaussian binomial, the bottom-row count at rank j>0 is g(r,j)−g(r−2,j)−(q+1−m)(g(r−1,j)−g(r−2,j)). For three pencils in rank six, delete z_{2i−1}=a z_{2i} for 0≤a<m_i, with each m_i≥2 and Σm_i≤q−2. The bottom row is then Σ_k w_k g(6−k,j), where w_k=[t^k]∏ᵢ(1−m_i t+(m_i−1)t²). In both cases Z_ij=g(r−i,j−i) for i>0.",
    "progress_signal": "For a single pencil H* is affine in m. At rank six check the endpoints and integers bracketing any interior quadratic minimum; at rank seven isolate the negative intervals of a polynomial of degree at most four in m. For three pencils start with the univariate thin slice (q−6,2,2), q≥11 prime."
  },
  {
    "idea": "4. Test rank-six truncations of PG(5,q) ⊕ U_{3,n}, for prime powers q and n≥4.",
    "why": "Only 19 types are needed, and one quartic covers every n at fixed q. The regimes n near q and near q² are motivated by changes in which rank-five flat types dominate the full flag count.",
    "compute": "Keep component-rank pairs (i,j) with i+j≤5 and append a single top. From (i,j) to a coordinatewise larger (k,l), multiply the Gaussian binomial [6−i choose k−i]_q by binom(n−j,l−j) if l<3, or by 1 if l=3. Set the top column to 1. Invert modulo x³: if h_i=[x^i]H*, then G=h₀+(h₁−5h₀)z+(h₂−3h₁+5h₀)z².",
    "progress_signal": "Each flag chooses at most two uniform labels before reaching the entire uniform factor, so disc(G) has degree at most four in n. Exact sign isolation either yields a failing integer or excludes the whole q-slice."
  },
  {
    "idea": "5. Use one fiber-count recurrence for two rank-seven searches: two pencils of affine 3-flats, and truncations of arbitrarily many affine planes with common directions.",
    "why": "Both constructions take all columns (c,u) with c in a common vector space C and u in a specified projection configuration. Enlarging the common direction space before adding a projection changes flag multiplicities by powers of the field order.",
    "compute": "For two pencils take dim C=3 and projection configuration U_{2,m} ⊕ U_{2,n}, represented by m,n distinct directions in separate binary-dimensional summands over F_p, 2≤m,n≤p+1. For the planes take dim C=2 and project onto m≥5 independent vectors over F_q, truncating to rank seven. A nonempty flat has type (d,U), with d its intersection dimension in C and U a nonzero projection flat. For an extension to (d′,U′), multiply the projection-superflat count by [dim C−d choose d′−d]_q q^((dim C−d′)(rk U′−rk U)), using the relevant field order. Start at (0,0); for truncation replace ranks ≥7 by one top.",
    "progress_signal": "For two pencils G is affine separately in m and n; first isolate disc(G) on (m,n)=(2,p+1), then test entire n-slices. For the affine planes G has degree at most six in m, so a degree-at-most-24 discriminant tests all m at fixed q."
  },
  {
    "idea": "6. Merge the shared-point projective geometries, their point deletion and truncation, and the same-field shared-line variant into one matched-subspace flag counter.",
    "why": "One computation compares retaining the gluing point, deleting it, and truncating the top. The fixed binary factor is just the s=2 slice. The shared-line geometry adds one possible intersection dimension without requiring point enumeration.",
    "compute": "For point gluing use component vector dimensions (3,4) or (4,4), orders q,s, and parallel connection at p. Test natural rank, rank-six truncation of (4,4), and the (4,4) 2-sum deleting p. For line gluing use two 5-spaces over F_q meeting in a 2-space, truncated to rank seven. Write a flat type (w,u,v) for common-intersection dimension and the two quotient dimensions. In a fixed (W,U,V)-flat the count of (w,u,v)-subflats is [W choose w]_q[U choose u]_q[V choose v]_s q^((W−w)u)s^((W−w)v); for line gluing s=q. Deleting p drops only (1,0,0); truncation keeps only original proper ranks below the cap. Count flags downward, using the original ambient type to count subflats of the new top.",
    "progress_signal": "Convert flag counts F(T) by β(J)=Σ_{T⊆J}(−1)^(|J|−|T|)F(T) and G(z)=Σ_S β([r−1]∖S)z^|S| over nonconsecutive S⊆[r−2] (Theorem 4.9). Isolate first on s=2 and on the one-variable shared-line family, then on unbalanced rays s=q^k. A negative interval counts only if it contains an admissible field order."
  },
  {
    "idea": "7. Combine complete split graphs, graphic thagomizers, K_{2,n}, and the arbitrary-arm tip-deleted thagomizers. Do not run the three-marked partition lattice separately.",
    "why": "Three marked vertices give exactly the clique-size-three split graph. Clique size two gives the tipped graphic thagomizer; deleting its hub edge gives K_{2,n}. The direct flat calculation avoids computing either KL polynomial.",
    "compute": "For a clique of p vertices joined to n independent vertices, truncate to rank seven (p+n≥9). From i clique-containing blocks and j remaining singletons to k,l the count is Stirling₂(i,k) binom(j,l) k^(j−l), at new rank p+n−k−l. For the arm variant take columns e_i+a e₀, 1≤i≤n, 0≤a<m over Q, optionally adjoining e₀. Types S_i choose one point on i arms; J_i contain i full arms and the tip if present, of rank i+1. Counts S_i→S_j are binom(n−i,j−i)m^(j−i); S_i→J_j and J_i→J_j have count binom(n−i,j−i). Omit J₀ when tipless. For truncations retain proper types below the cap and append one top.",
    "progress_signal": "For each fixed clique size, seven values of n recover each rank-seven gamma coefficient (degree ≤6), including the entire three-marked family. For the two-hub variants compare tipped and tipless at the same parameters; for natural ranks above seven use an exact Sturm count on the square-free part, rather than a discriminant sign alone."
  },
  {
    "idea": "8. Test independently branching rank-three planes: M=Tr₆(N₁ ⊕ N₂ ⊕ N₃), with N_i=Tr₃(U_{2,q_i}^{⊕p_i}), p_i≥2 and q_i≥3.",
    "why": "Six independent size parameters change the balance between long lines and two-point lines. The cost of evaluating a parameter tuple does not grow with its ground set, although excluding the entire parameter space is harder than excluding a single slice.",
    "compute": "For each proper rank set T⊆[5], sum over three nondecreasing rows of component ranks 0,…,3 with column sums T in increasing order. Weight each row by 1, p_i q_i, p_i+c_i, or p_i q_i+2c_i according as it visits neither of ranks 1,2, just 1, just 2, or both, where c_i=binom(p_i,2)q_i². Multiply the three weights to count flags, then apply the flag transform.",
    "progress_signal": "Start with asymmetric branches rather than just the diagonal. Fixing five parameters leaves a discriminant of degree at most four in the sixth, allowing exact exclusion or certification on an unbounded integer slice."
  },
  {
    "idea": "9. Test the rank-six gain-labeled K_{2,4}: take the six coordinate columns and e₁−z e_j for z∈μ_n, e₂−z e_j for z∈μ_m, j=3,…,6, with 2≤m<n and m dividing n.",
    "why": "The two line sizes can be far apart, while four-cycles couple the hubs. This has a cheap quadratic root test but requires more careful state bookkeeping than the preceding families.",
    "compute": "Count flags downward using annihilators: record zero coordinates and connected blocks of nonzero coordinates with fixed ratios. In the block containing hub 2 mark leaves whose ratio to it lies in μ_m. Splitting a nonzero block restricts ratios uniquely. A block B released from zero has weight n^(|B|−1) if it omits 2; otherwise its weight is n^[1∈B] m^a (n−m)^(b−a), for a specified set of a marked leaves out of its b leaves. Retain only blocks connected by the available hub-1 edges and marked hub-2 edges. Rank is six minus the number of nonzero blocks.",
    "progress_signal": "The released blocks along a flag are disjoint, giving total discriminant degree at most ten. Substitute n=km for integer k≥2 before isolating roots so every tested integer m≥2 satisfies the divisibility constraint."
  },
  {
    "idea": "10. Test the rational heptagon of projective lines: take [e_i] and [e_i+k e_{i+1}] cyclically, with 1≤k≤a on sides 1,3,5 and 1≤k≤b on the others.",
    "why": "There are more flat types than in the preceding projective examples, but only 20 parameter evaluations are needed to recover the exact gamma polynomial for every positive a,b.",
    "compute": "A proper flat records its coordinate vertices S and a forest A of singly marked sides on the complement; sides internal to S are full. Rank is |S|+|A|. A transition to (T,B) requires S⊆T and every old marked side to be internal to T or retained in B. Its count is the product of the side sizes for B∖A. The odd-cycle determinant 1+∏k_i is nonzero, so no extra cycle-closure case is needed.",
    "progress_signal": "Each side acquires a single mark at most once per flag. Interpolate the coefficients of G, not its discriminant, on a=1,…,4 and b=1,…,5 using their bidegree bound (3,4). Then isolate disc(G) on integer slices."
  },
  {
    "idea": "11. Test rank-seven truncated graphic matroids of triangles whose three sides are replaced by a,b,c≥2 internally disjoint paths of length two.",
    "why": "Four-cycle and six-cycle flats vary at different rates, Σ binom(n_i,2) versus abc. This is a distinct graphic search, but its connected-partition templates cost more than the split-graph recurrence.",
    "compute": "For each nonempty proper rank set T⊆[6], count connected-partition refinement chains on labeled templates with k_i interiors on side i, requiring the largest partition to use every interior in a nonsingleton block. Every such block contains a triangle vertex, so Σk_i≤6. Multiply each template count by ∏ᵢ binom(n_i,k_i), where n=(a,b,c), and sum to obtain F(T); set F(∅)=1. Apply the flag transform.",
    "progress_signal": "Only 84 multiplicity templates, each on at most nine vertices, are needed. The cubic discriminant has total degree at most 24. Fixing a,b and isolating its negative intervals in c gives an exact integer witness or excludes that entire slice."
  }
]
