[
  {
    "idea": "Delete a pencil of hyperplanes from PG(5,q), including the Bose–Burton boundary case.",
    "why": "One quadratic inequality tests every pencil size at a fixed field order. The same calculation covers PG(5,q) minus PG(3,q), so it needs no separate search.",
    "compute": "Fix a codimension-two subspace D. For 1≤t≤q−1 delete t hyperplanes through D; for t=0 delete D alone. In the opposite flat lattice the number of proper rank-j elements is N_j=[6:j]_q−t[5:j−1]_q+(t−1)[4:j−2]_q, with invalid Gaussian binomials zero. Their lower intervals are full subspace lattices. Thus for nonempty rank set T in the original lattice, reverse the ranks to J={6−i:i∈T}, multiply N_max(J) by the Gaussian count of the remaining flag inside that space, and set W(∅)=1. Here and below the exact flag transform is β(R)=Σ_{T⊆R}(−1)^(|R|−|T|)W(T); by Theorem 4.9, γ_k=Σ_S β([r−1]∖S) over nonconsecutive k-subsets S of [r−2], and H*=(1+x)^(r−1)Γ(x/(1+x)^2) for Γ(z)=Σ_k γ_k z^k.",
    "progress_signal": "At rank six, Δ=γ₁²−4γ₀γ₂ is at most quadratic in t. Check its minimum on the admissible integers using the endpoints and integers adjacent to any interior vertex. An explicit (q,t), Γ and Δ<0 certify failure; a nonnegative minimum clears that q."
  },
  {
    "idea": "Balance the two hyperplane types in Tr₆(PG(4,q) ⊕ U₂,ₙ).",
    "why": "The competing hyperplane counts coincide at n=q²+1. This gives a specific scale to test, while the full line-size search still costs only a quadratic inequality.",
    "compute": "For each flag of proper ranks t_i≤5, sum over weakly increasing line ranks a_i∈{0,1,2} such that b_i=t_i−a_i increase weakly in [0,5]. The weight is the Gaussian count of the b_i-flag in dimension five, multiplied by n exactly when some a_i=1. Apply the flag transform. Every γ coefficient is affine in n.",
    "progress_signal": "Isolate the negative intervals of Δ(q,n)=γ₁²−4γ₀γ₂ for n≥3. First test the univariate polynomial Δ(q,q²+1), then the whole n-range at fixed prime powers q. Only an admissible pair with an exact negative value is a counterexample."
  },
  {
    "idea": "Vary the number of large hyperplanes in the rank-seven polynomial-graph paving matroids.",
    "why": "Only flags reaching rank six change. One quartic sign calculation tests up to q⁶ distinct matroids at once, without constructing their flat lattices.",
    "compute": "For prime q≥7 select the first m degree-at-most-five polynomials over F_q in lexicographic coefficient order, 1≤m≤q⁶. Their graphs in F_q² are hyperplanes, together with all six-sets not contained in a selected graph; distinct graphs meet in at most five points. Start with Boolean subset-flag counts through rank six on q² points. For a flag ending at rank six, add m times the difference between the lower flag count in a q-set and binom(q,6) times that in a six-set. Transform these counts to the cubic Γ.",
    "progress_signal": "At each q, isolate the negative intervals of disc(Γ) as a polynomial of degree at most four in m. An integer in such an interval gives an explicit matroid and a negative cubic discriminant; if no interval contains an admissible integer, all m at that q are cleared."
  },
  {
    "idea": "Enlarge one plane of PG(5,q) by m generic points.",
    "why": "Unlike a line-size perturbation, this changes flag counts on two scales, m and binom(m,2). Only three exact computations per q are needed to recover every gamma coefficient for all m.",
    "compute": "Add [1:s_i:t_i:0:0:0] with algebraically independent coordinates in the distinguished plane D. A flat either has rational span W containing D and includes all labels, or has rational part W and a label set I with dim(W∩D)+|I|<3. Count flags by rational dimension, intersection dimension and nested label sets. Inside W of dimension w with dim(W∩D)=s, the count of u-spaces meeting D in dimension v is q^((u−v)(s−v))[s:v]_q[w−s:u−v]_q. Before a flag first spans D it has used at most two labels; afterward there are no label choices. Interpolate each γ coefficient at m=0,1,2, not the discriminant itself.",
    "progress_signal": "Isolate the negative intervals of the resulting quartic-or-lower Δ(q,m)=γ₁²−4γ₀γ₂. A nonnegative integer m in one, together with the specialized quadratic Γ, certifies failure."
  },
  {
    "idea": "Use one shared-point flat calculation for projective 2-sums, truncated gluings and a geometry with an attached line.",
    "why": "Keeping, deleting or truncating at the shared point changes interval weights without requiring a new enumeration method. Start with the rank-six cases, where a quadratic discriminant suffices.",
    "compute": "Test PG(2,q) ⊕₂ PG(3,s); the rank-six truncation of PG(3,2ᵃ) and PG(3,2ᵇ) glued at a point; and the rank-seven parallel connection of PG(5,q) with U₂,ₘ₊₁. In the parallel connection a flat has component dimensions i,j and a common point-containment bit e, of rank i+j−e. Inside an a-space with bit f, the number of i-subspaces containing the point is f[a−1:i−1]_q; subtract from [a:i]_q for the avoiding count. Multiply the two component counts for the same lower bit. For the arbitrary line use its m+1 singleton flats. For the 2-sum omit just the shared singleton; for truncation count only flags below rank six.",
    "progress_signal": "Compute Γ from the resulting flags. At fixed q isolate the negative discriminant intervals in the second parameter, checking its allowed field orders or line sizes. For the attached line the cubic discriminant has degree at most four in m; the limiting multiple root at −1 is not a certificate."
  },
  {
    "idea": "Search direct products of two geometries, including the projective-line and affine-line variants.",
    "why": "Independent parameters cost only 20 or 24 rank-pair states. PG(2,q) ⊕ PG(3,s) has the cheaper cubic test; PG(6,q) ⊕ U₂,ₙ and AG(6,q) ⊕ U₂,ₙ have a fourfold limiting collision at −1.",
    "compute": "Count flags of rank pairs by multiplying factor subflat counts. Within rank i the rank-k count is [i:k]_q for projective geometry, q^(i−k)[i−1:k−1]_q for affine geometry when k>0, and one for the bottom flat. For the line the only nontrivial count is n points below its top. Apply the flag transform; each flag uses a line-point choice at most once, so the line-family gamma coefficients are affine in n.",
    "progress_signal": "For the two projective factors seek a negative cubic discriminant. For either rank-nine line family, use the square-free part S of the gamma quartic: fewer than deg(S) negative roots by exact Sturm variations certifies failure. A quartic discriminant sign alone does not decide the search."
  },
  {
    "idea": "Retain a full projective hyperplane and parallel affine slices, including unions of hyperplanes from a pencil.",
    "why": "Slice density gives an affine interpolation of the gamma coefficients, not merely two endpoint tests. Taking the slices themselves to be affine hyperplanes also covers the retained-pencil proposal, which keeps the common subspace rather than deleting it.",
    "compute": "At rank seven retain infinity in PG(6,p) and the translates U+s e for t distinct scalars, with dim U=a and e outside U. Start at a=2; a=5 gives a pencil of t+1 hyperplanes including infinity. For each k-direction W, the number of affine k-flats of that direction meeting the retained set is p^(a−dim(U∩W)) times 1 if e∈U+W and times t otherwise. Sum by Gaussian subspace counts. To count a flag with affine members, choose its smallest affine member from these counts, choose its lower infinity flag in its direction, and count its superspaces by Gaussian binomials. Count infinity-only flags separately.",
    "progress_signal": "The cubic discriminant is at most quartic in t. Isolate its negative intervals and test for integers 1≤t≤p. A negative specialized discriminant, not real-rootedness at either endpoint, decides a failure."
  },
  {
    "idea": "Truncate rational lines through an omitted common point to rank seven.",
    "why": "This non-product family has only twelve proper-flat types. It is inexpensive to vary both the number of lines and their length.",
    "compute": "Use columns e_i+j e₀ for 1≤i≤n, 1≤j≤q, with n≥7, q≥3, and truncate the vector rank at seven. Proper flats are transversals on i≤6 lines, or unions of s whole lines with 1≤s≤5. Their top-level counts are binom(n,i)q^i and binom(n,s). Inside a transversal use ordinary subset counts; inside a whole-line union use binom(s,i)q^i for transversals and binom(s,t) for smaller whole-line unions. Multiply these counts along flags and transform to Γ.",
    "progress_signal": "For fixed line length q, isolate disc(Γ) in n, including its unbounded sign interval. An integer n≥7 with negative discriminant certifies failure; q here is a line length, not a field order."
  },
  {
    "idea": "Test the remaining rank-seven truncations of direct sums: a projective hyperplane plus free points, and mixtures of long lines and triangles.",
    "why": "Both use the same coefficient extraction because truncation preserves every flag through rank six. The projective variant has a limiting collision; the line mixture varies point choices independently of whole-line jumps.",
    "compute": "For Tr₇(PG(5,q) ⊕ Uₙ,ₙ), distribute each flag rank increment between the factors and multiply Gaussian projective flag counts by ordinary subset-flag counts. For Tr₇(U₂,ₛ^⊕m ⊕ U₂,₃^⊕n), use m,n≥1, m+n≥4, s≥4. For a flag with step variables z_i, one line contributes L_s=1+sΣz_i+Σz_i²+sΣ_{i<j}z_i z_j. Extract the monomial of the prescribed rank increments from L_s^m L_3^n. Total degree at most six suffices in both calculations.",
    "progress_signal": "For fixed field order in the first family, or fixed block counts in the second, isolate the cubic gamma discriminant in the remaining integer parameter. A negative interval must contain an admissible integer; a limiting collision or a negative interval between integers does not count."
  },
  {
    "idea": "Search graphic matroids of Kₐ,ᵦ joined to a clique K_c, treating K₂,ₙ as a fast subfamily.",
    "why": "The imbalance and clique size can vary independently. The supplied exact quadratics already clear K₂,₄ and K₃,₃, so neither needs retesting.",
    "compute": "A flat is a connected-block partition. If i pure A-singletons and j pure B-singletons remain, the other k blocks each meet the clique or both bipartition classes; the simplified quotient is G(i,j,k). Count such partitions by choosing the singletons and partitioning the labeled remainder into k eligible blocks. With count T, N=a+b+c and d=N−i−j−k, compute H(a,b,c)=(−x)^(N−1)−Σ_{d>0}T(−1)^d(1+x+⋯+x^d)H(i,j,k), starting with H=1 on one vertex. This aggregates the defining incidence inverse by quotient type.",
    "progress_signal": "Start with K₂,ₙ for n≥5, then small balanced and clique-augmented graphs. Report the triple, integer H and Sturm variations at −∞ and 0 for H/gcd(H,H′). Since H(0)>0, a variation difference below its square-free degree is an exact certificate."
  },
  {
    "idea": "Sweep full projective geometries PG(r−1,q), prioritizing q=2,3 and increasing rank.",
    "why": "This is the cheapest baseline, but less promising at large q: at fixed rank the rescaled gamma polynomial tends to a path matching polynomial with simple negative zeros.",
    "compute": "Set H₀=1 and H_n=Σ_{j=1}^n [n:j]_q H_{n−j}∏_{i=1}^{j−1}(q^i x−1). The product is exactly the reduced sign-twisted reverse characteristic kernel of a rank-j interval. For a fixed rank, extract Γ and isolate its discriminant zeros in q≥2 rather than scanning arbitrarily large field orders.",
    "progress_signal": "Use one exact Sturm count per complementary interval and test exceptional prime powers separately. A failure requires an explicit (r,q) and a specialized square-free polynomial with fewer negative roots than its degree; the large-q limit cannot supply that witness."
  }
]
