[
  {
    "idea": "Test point gluings first: PG(5,q) joined to an (m+1)-point line, then pairs of projective geometries with the common point retained or deleted, or with the gluing truncated to rank six.",
    "why": "The line case has the clearest target: on m=q² the proposed normalized limit has a fourfold zero at −1. A multiple real zero can split either way. The same small computation covers the proposed projective 2-sums without a separate deletion formula.",
    "compute": "Common exact test for all entries: let Z_uv count type-v superflats of a fixed type-u flat, or consistently count type-u subflats in a fixed type-v flat. For rank gap d set B_uv=(−x)^d Z_uv and A_uv=(−1)^d(1+x+⋯+x^d)Z_uv. The supplied kernel and reduction definitions give H*=(A⁻¹B)_{bottom,top}. In rank r=6 or 7, extract G from H*=(1+x)^(r−1)G(x/(1+x)²); only coefficients through x² or x³ are needed. By gamma positivity, failure is equivalent to a negative discriminant of G at its actual degree; degrees below two cannot fail. For the gluings, type (e,a,b) records common-point membership and the two quotient dimensions. Its number of (l,i,j)-subflats is [a:i]_q[b:j]_t q^((e−l)i)t^((e−l)j) for coordinatewise comparable types, with Gaussian brackets. Use t=m for the line. For point deletion omit only (1,0,0); for truncation retain proper ranks below six and use the original top's subflat counts at the new top.",
    "progress_signal": "Sturm-test disc G(q,q²) first. At fixed q the line discriminant is at most quartic in m. For the PG(3,2)–PG(3,Q) gluing, seven exact Q evaluations recover G because each coefficient has Q-degree at most six. Report an admissible parameter, specialized G and negative integer discriminant; a nonnegative slice excludes only that slice."
  },
  {
    "idea": "Use one recurrence for two rank-seven projective deletions: remove an s-dimensional subspace, or remove m hyperplanes of one pencil.",
    "why": "Only the first nonempty flat differs from full projective geometry: every interval above it is a subspace lattice. This gives a cheaper test than computing KL polynomials or enumerating flags, and each subspace-deletion slice can be decided for all field sizes.",
    "compute": "Write C(n,j)=[n:j]_q, zero for j>n, and c_j=(−1)^j(1+x+⋯+x^j). Compute P_0=1 and P_n=(−x)^n−Σ_{j=1}^n C(n,j)c_j P_{n−j}. Then H*=(−x)^7−Σ_{j=1}^7 N_j c_j P_{7−j}. For subspace deletion use N_j=C(7,j)−C(s,j), 1≤s≤6. For pencil deletion use N_j=C(7,j)−mC(6,j)+(m−1)C(5,j), with q prime and 2≤m≤q−1. The latter counts surviving spans because at most q proper subspaces cannot cover a vector space over F_q.",
    "progress_signal": "Isolate the discriminant roots in q for each of the six s values and for the boundary m=q−1. Intersect negative intervals with admissible field sizes. For any fixed prime q the remaining test is at most quartic in m."
  },
  {
    "idea": "Partially fill the hyperplane at infinity of an affine geometry: use m collinear points in rank seven, or k normal-rational-curve points in rank six.",
    "why": "Both constructions have the same two kinds of flats. The collinear case is affine in m; the curve case varies a rank-five uniform restriction but still needs only the quadratic gamma discriminant.",
    "compute": "Keep all projective points outside a hyperplane W. Inside W take U_{h,k}: h=2 with 2≤k≤q+1 on a line, or h=5 with columns (1,t,t²,t³,t⁴), 0≤t<k, for prime q and 5≤k≤q. Vandermonde determinants certify the latter restriction. From an infinity flat of rank i, the number of ambient rank-j superflats outside W is [r−i:j−i]_q−[r−1−i:j−i]_q. Within infinity the strict extension count is binom(k−i,j−i) for j<h and one for j=h. From an outside flat all extensions have count [r−i:j−i]_q. Include the bottom as an infinity flat and solve AH=B.",
    "progress_signal": "At fixed q, isolate negative intervals of the discriminant in k and intersect them with the allowed integers. Its degree is at most four for the line and eight for the curve: a flag chooses at most h−1 individual infinity points before reaching their full span."
  },
  {
    "idea": "Search rank-seven pencils of lines with a common spine, treating spine deletion and unequal page sizes in the same model.",
    "why": "This merges the seven-line, variable-number-of-lines and generalized thagomizer proposals. The three-long-line slice is particularly cheap: four evaluations determine the entire gamma cubic as a function of the long-line size.",
    "compute": "Use columns e_i+j e_0 on page i of size s_i, optionally include e_0, and truncate to rank seven. Proper flats are transversals T_I of rank |I| and full-page flats D_I of rank |I|+1; D_I includes the spine when present, and D_empty exists only then. For I⊆J, upward counts are ∏_{j∈J−I}s_j for T_I→T_J and one for T_I→D_J or D_I→D_J. Add the unique top and group equal-size pages by binomial multiplicities. Test three size-m pages with four size-3 pages, then with n size-2 pages; also test equal-size pages with the spine retained.",
    "progress_signal": "On the first slice interpolate G at m=2,3,4,5 and Sturm-test the degree-at-most-12 discriminant on all integers m≥2. With n variable, seven n values suffice as well: no proper flag uses more than six pages."
  },
  {
    "idea": "Truncate products of standard lattices: start with PG(3,q) ⊕ PG(3,s) in rank six and PG(3,q) ⊕ U_{4,n} in rank seven; then test the Boolean–partition–subspace product.",
    "why": "Truncation couples factors with different interval weights while leaving every proper-flat extension count explicit. The first two cases have only two rank coordinates; the three-factor case costs more but admits an exact test of its entire one-parameter family.",
    "compute": "Use tuples of component ranks below the truncation rank and one new top. Multiply upward extension counts: [d−i:j−i]_q in a projective factor of vector dimension d, binom(n−i,j−i) below a uniform top, and one to a uniform top. In the three-factor case set u=3^m, m≥3, and truncate the free matroid on u² elements, the cycle matroid of K_u and PG(2m−1,3) to rank seven after direct sum. From ranks (i,j,k), increments (a,b,c) have weight binom(u²−i,a) S(u−j,u−j−b) [2m−k:c]_3, where S is a Stirling number of the second kind.",
    "progress_signal": "For the first two families, isolate negative discriminant intervals in the second parameter at fixed q. For the third, each flag count has u-degree at most 12: the three factors contribute degrees at most 2a, 2b and 2c per step. Thus 49 exact evaluations recover the discriminant, and Sturm isolation tests every power 3^m."
  },
  {
    "idea": "Test two-branch laminar matroids, starting with branch caps 3 and 4 under a rank-six root, then caps 3 and 5 under a rank-seven root.",
    "why": "The branch tops affect flags at different ranks. The rank-six search varies both line counts and line lengths with only 5×7 branch-type pairs; the rank-seven version allows five independent lengths.",
    "compute": "For a branch of s lines of length q and cap h, type (i,j) means i singleton lines and j full lines, with i+2j<h; add the branch top. A fixed type-(u,v) flat contains [X^iY^j](1+X)^u(1+qX+Y)^v subflats of type (i,j); use (1+qX+Y)^s at the top. Multiply counts across branches, retaining proper total ranks below the root cap. For rank seven use two lines in the cap-3 branch and three in the cap-5 branch. Track lines individually: a full-to-singleton transition on line i has weight n_i.",
    "progress_signal": "Test the rank-six quadratic discriminant with asymmetric line lengths and counts. In rank seven, each line contributes its length at most once per flag, so the 32 evaluations on {3,4}⁵ recover G for all lengths n_i≥3."
  },
  {
    "idea": "Truncate m affine-plane pages sharing a two-dimensional direction space to rank seven.",
    "why": "Unlike a pencil of lines, the same rank admits a whole page, parallel lines on two pages, or singleton points on three pages. Both q and m change their relative flag counts, with at most 16 types before the top.",
    "compute": "Over F_q take all e_i+u for u in a common two-space U and 1≤i≤m, with m≥5; omit U itself. A proper nonempty flat selects a pages and a coset of one common c-dimensional subspace on each, with rank a+c≤6. From (a,c) to a larger (b,d) the count is binom(m−a,b−a)[2−c:d−c]_q q^((2−d)(b−a)). Start at (0,0), require b≥1 for nonempty types, and add the rank-seven top.",
    "progress_signal": "For fixed prime power q, seven m evaluations recover G since a proper flag uses at most six pages. Isolate negative intervals of its degree-at-most-24 discriminant and check all integers m≥5, including the unbounded interval."
  },
  {
    "idea": "Test two pencils of projective 3-spaces over a shared projective plane, beginning with one minimal and one full pencil.",
    "why": "The two direction choices can be varied independently. Despite three parameters, four evaluations at each field size recover the dependence of G on both pencil sizes.",
    "compute": "In F_q^7=D⊕A⊕B of dimensions 3,2,2, take the projective points of D⊕ℓ for m selected directions in A and n in B, with q prime and 2≤m,n≤q+1. Type (c,i,j) records intersection dimension with D and the two projection dimensions. For a coordinatewise extension to (C,I,J), use [3−c:C−c]_q q^((3−C)(I−i+J−j)), multiplied by m for an i=0→I=1 step and n for a j=0→J=1 step. These 36 types give Z directly.",
    "progress_signal": "Sturm-test the asymmetric slice (m,n)=(2,q+1) in q. Each flag chooses at most one direction per pencil, so G is separately affine in m,n; at fixed q,n the discriminant is at most quartic in m."
  },
  {
    "idea": "Merge the two Vámos-type proposals as four-block expansions with five exceptional block pairs.",
    "why": "The same flat enumerator handles both ranks. Five block pairs span hyperplanes while the sixth spans the matroid, so changing block sizes weights inequivalent hyperplanes rather than merely duplicating points.",
    "compute": "Use block rank f(empty)=0, singleton cap c, exceptional-pair rank r−1 for pairs 12,13,14,23,24, and rank r on the remaining sets of size at least two. Take (r,c)=(2k,k), k≥3, or (7,4). The expansion rank is R(a)=min_J(f(J)+Σ_{i∉J}a_i), with counts capped at c. Encode a full block by c; retain a type exactly when incrementing any nonfull coordinate raises rank. For a≤b the upward count is ∏_{i:b_i<c}binom(n_i−a_i,b_i−a_i); full target blocks contribute one.",
    "progress_signal": "Start with k=3 and sizes (N,N,3,3), where one quadratic gamma discriminant can be sign-tested over all N≥3. Next use rank seven and sizes (m,m,n,n): each G coefficient has degree at most six in either parameter, so a 7×7 grid determines it exactly."
  },
  {
    "idea": "Use the six-cycle of edge bundles as a generic baseline, then test the root-of-unity variant with balanced cycles.",
    "why": "This is the costliest initial enumeration, but it separates two effects: independently varying six line lengths and introducing a known number of circuit-hyperplanes. Neither requires constructing a large specialized matroid.",
    "compute": "For the bicircular baseline, encode each side as empty, singleton or full. Rank is six minus the number of tree components, including isolates; represent a full side by two edges. Keep states where incrementing any nonfull coordinate raises rank. A flag weighs ∏n_i over sides visiting singleton state. For the gain variant include the six coordinate columns and use gains 2,3 on each directed side as the generic reference; reweight each flag by m_i/2 per side visiting a singleton. For root-of-unity orders m_i there are K=∏m_i/lcm(m_i) balanced cycles. For each, change the flag count at ranks T∪{5} by u_6(T)−6u_5(T), where u_j counts subset flags of ranks T⊆{1,2,3,4} in a j-set. Other rank sets are unchanged. Apply flag inclusion-exclusion and the paper's stable-set gamma formula to the corrected counts.",
    "progress_signal": "For the bicircular family, fixing five lengths leaves a quadratic discriminant inequality in the sixth. For the gain variant, compare equal orders with pairwise coprime orders using the exact K correction. Only a specialized gamma triple (a,b,c) with b²−4ac<0 certifies failure."
  }
]
