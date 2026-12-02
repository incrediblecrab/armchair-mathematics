[
  {
    "idea": "Search PG(b−1,q) ⊕ U_{2,m}, first at b=7, then at b=5, for prime powers q and integers m≥3.",
    "why": "The rank-nine case has a specific failure mechanism worth testing first: at fixed m and q→∞, four roots coincide at −1. Only 24 states are needed to determine how they split. The limit itself is not a counterexample.",
    "compute": "Put u=1/q, v=1/(m−1), and J_d=x+⋯+x^(d−1), with J_1=0. For 0≤i≤b, 0≤j≤2 compute h_ij=1+Σ [i choose a]_u [j choose c]_v J_d h_ac over a≤i, c≤j, d=i+j−a−c≥2; brackets are Gaussian binomials. This is the penultimate-flat recurrence normalized by the bottom-to-top Möbius magnitude. Thus H*=q^(b(b−1)/2)(m−1)h_b2. Write h_b2=(1+x)^(b+1)G(x/(1+x)^2). For b=7 the limiting G is 1+(13+7v)t+15(1+v)t².",
    "progress_signal": "At finite (q,m), report G and a negative-root Sturm count for G/gcd(G,G′) below its degree. This is decisive because G(0)>0 and each negative gamma root lifts to two negative reciprocal roots. For the lower-rank searches below, with rank r and k=floor((r−1)/2), use C(y)=y^k G(1/y): gamma-positivity makes disc(C)<0 equivalent to failure for k=2 or 3, even if G loses degree."
  },
  {
    "idea": "Run one recurrence for cyclic Dowling geometries Q_r(C_m), r≥6, m≥3, and for complete graphs K_n with n≥9.",
    "why": "This is the cheapest increasing-rank search. The complete-graph case is the same recurrence at m=1, r=n−1. K_8 already supports the conjecture: its gamma polynomial is 14(360+10537t+29766t²+6120t³), with signs −,+,−,+ at −5,−1,−1/4,0.",
    "compute": "The Dowling matroid has columns e_i and e_i−ω^a e_j for i<j, 0≤a<m, with ω a primitive mth root of unity. Set w(i,j)=[t^j]∏_{h=0}^{i−1}(t+1+hm). These are the absolute Möbius sums over corank-j flats, whose upper intervals are Q_j. Compute B_0=1, B_i=Σ_{j<i}w(i,j)J_{i−j}B_j and H_r=Σ_{j=0}^r w(r,j)B_j. The first Möbius step has no J factor. Sliding coefficient sums give all ranks through R in O(R³) integer operations at fixed m.",
    "progress_signal": "Report (r,m), the exact gamma polynomial, and a square-free Sturm deficit. To decide all m at a fixed rank, form the Hermite matrix of Newton sums of H_r and isolate the signs of the coefficients of det(zI+Hermite) as polynomials in m after clearing positive denominators. A negative coefficient at an admissible integer certifies nonreal roots."
  },
  {
    "idea": "Test the rank-seven 2-sum of U_{4,m+1} and U_{4,n+1} along a deleted point, with 5≤m≤n.",
    "why": "Two independently variable widths change the multiplicities of Boolean and non-Boolean intervals. Unlike the uniform summands themselves, their 2-sum is not covered by the uniform result. The entire search uses 23 flat types and a cubic discriminant.",
    "compute": "On side counts (i,j) the rank is min(i,4)+min(j,4)−1_{i≥4 and j≥4}. The types are [0,3]², (m,j) for j≤2, (i,n) for i≤2, and (m,n). Set Z_st=binom(t₁,s₁)binom(t₂,s₂) for s≤t, zero otherwise. Use this incidence-matrix rule here and below: for rank difference d set F_st=(−x)^d Z_st and A_st=(−1)^d(1+x+⋯+x^d)Z_st on incidences. Then H*=(A⁻¹F)_{bottom,top}. Indeed the twisted reversed kernel is F⁻¹D_{−1}(Z), where D_u scales entries by u^d, so its reduced kernel is −F⁻¹A.",
    "progress_signal": "For fixed m, isolate the negative-sign intervals of the reciprocal gamma cubic's discriminant in n. An integer n≥m in one gives the explicit 2-sum, cubic, and negative discriminant; if none exists, the whole slice is excluded."
  },
  {
    "idea": "Test rank-seven truncations of PG(n−1,q) after deleting all points of an s-dimensional vector subspace, n≥7 and 1≤s<n.",
    "why": "Only the smallest subspace of a flag needs a deletion correction. At fixed q and codimension, one polynomial of degree at most 24 tests infinitely many ambient dimensions.",
    "compute": "For T={i₁<⋯<i_h}⊆[6], the flag count is f(T)=([n choose i₁]_q−[s choose i₁]_q)∏_{j<h}[n−i_j choose i_{j+1}−i_j]_q, with f(∅)=1. Every surviving subspace is spanned by its points outside the deleted flat. Use the paper's flag-to-gamma rule here and below: β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T), and G(t)=Σ_S β([r−1]∖S)t^|S| over subsets S⊆[r−2] with no consecutive entries. Then H*=(1+x)^(r−1)G(x/(1+x)^2).",
    "progress_signal": "Fix q and c=n−s. Each flag count has degree at most six in X=q^n, so isolate the negative intervals of disc(C) in X and test whether they contain admissible powers q^n. Report (q,n,s), C, and its negative discriminant, not merely a negative interval between powers."
  },
  {
    "idea": "Search rank-eight expansions of the doubled Vámos block polymatroid with sizes (m,m,n,n), starting with m=n².",
    "why": "Five pairs of blocks have rank six but the sixth pair spans. This gives a structurally different test from the geometric families. The larger state space is offset by exact interpolation: 19 evaluations decide the diagonal search and 49 determine the full two-parameter gamma polynomial.",
    "compute": "Set p(∅)=0, p(i)=4, p(ij)=6 except p(34)=8, and p(S)=8 for |S|≥3. For block counts v use R(v)=min_S(p(S)+Σ_{i∉S}v_i). For block size N_i retain counts 0,1,2,3,N_i; a profile is flat iff adding one element in each nonfull block, tested separately, raises R. Use the incidence-matrix rule with Z_uv=∏_i binom(v_i,u_i). In a flag, each block supplies at most three individual points before becoming full, so every gamma coefficient has degree at most six separately in m,n and at most 18 on m=n².",
    "progress_signal": "Interpolate the reciprocal gamma cubic on n=4,…,22 for the diagonal, or on {4,…,10}² for the full family. Isolate negative discriminant intervals and verify any candidate integer pair directly with the profile recurrence. A diagonal exclusion does not exclude other aspect ratios."
  },
  {
    "idea": "Test projective spaces glued at one deleted point: two pages of vector dimensions (3,4), then three pages of dimensions (3,3,3).",
    "why": "The two-page construction tests a rank-six 2-sum in 23 states. The three-page version costs 53 states but adds an independent field order and a cubic test. Both vary the flag counts before and after the common point enters the span.",
    "compute": "Use coordinate pages sharing only P=⟨e₀⟩ over an algebraic closure, taking q_i-rational points on page i except P. Use powers of 2 for two pages, powers of a common prime for three. Type a flat by its page dimensions u_i and ε indicating whether its span contains P. Its rank is Σu_i−(number of pages−1)ε; omit the ε=1 type with every u_i=1. For lower type (u,ε) in upper type (v,δ), the lower-flat count is Z=∏_i q_i^((u_i−ε)(δ−ε))[v_i−δ choose u_i−ε]_{q_i} if ε≤δ, zero otherwise. Apply the incidence-matrix rule.",
    "progress_signal": "Fix all but the last page order and isolate the negative intervals of disc(C) in that order. A power of the required prime in such an interval gives an exact quadratic or cubic certificate; otherwise all extensions of those fixed pages are excluded."
  },
  {
    "idea": "Test rank-seven truncations of rational shared-tip legs: m two-point legs and n p-point legs, with m,n≥1, m+n≥7, p≥3.",
    "why": "Increasing p multiplies the choices on a new leg only while a flat avoids the omitted tip. This changes flag weights at a specific transition, and at most 49 states suffice regardless of p.",
    "compute": "On leg i take e_i+k e₀ for k from zero to one less than the leg size; omit e₀. A proper flat using i short and j long legs is thin (one point per leg, rank i+j) or thick (all points on each used leg, rank i+j+1, i+j>0). Keep ranks below seven and add the top. For an extension to (u,v), start with binom(m−i,u−i)binom(n−j,v−j); multiply by 2^(u−i)p^(v−j) for thin-to-thin, and forbid thick-to-thin. Each flat has one extension to the top. These upper-flat counts give Z for the same incidence-matrix rule.",
    "progress_signal": "At fixed m,n, at most six powers of p accumulate along a flag, so the cubic discriminant has degree at most 24 in p. Exact interpolation and sign isolation decide every integer p≥3; verify a failing value directly from its transition counts."
  },
  {
    "idea": "Search rank-seven truncations of the cycle matroids of K_{a,b}, with 4≤a≤b.",
    "why": "Imbalance changes even the relative weights of flats of the same rank: a three-edge star has Möbius magnitude one, a four-cycle three. This costs more setup than a rank-only recurrence, but the setup is independent of a,b.",
    "compute": "For a flag whose largest proper rank is k≤6, enumerate mixed connected block types with multiplicities m_ij satisfying Σ(i+j−1)m_ij=k. Put I=Σi m_ij and J=Σj m_ij. The number of flats of this type is (a)_I(b)_J/∏[(i!j!)^m_ij m_ij!], using falling factorials. Count the smaller flags once in the product of the corresponding K_{i,j} flat lattices by connected-partition refinement. Sum to obtain f(T), then use the flag-to-gamma rule.",
    "progress_signal": "Since I,J≤6, each cubic coefficient has degree at most six in each side size. For fixed a, isolate the discriminant's negative intervals in b and check for an integer b≥a. Report the graph parameters, cubic, and exact discriminant."
  },
  {
    "idea": "Use one flag counter for projective geometries with hyperplanes deleted: one pencil in rank r≥5, two independent pencils in rank six, or evaluation hyperplanes in rank six.",
    "why": "These deletion proposals differ only in the ranks of subsets of hyperplane normals. They are inexpensive whole-parameter checks, although the rank-six cases probe only a quadratic gamma polynomial.",
    "compute": "Over F_q with q prime, delete at most q−1 hyperplanes with normal set D. A surviving j-space is spanned by its retained points, and their number for j>0 is N_j=Σ_{U⊆D}(−1)^|U|[r−rank(U) choose j]_q. Count a flag by N_{i₁} times the ordinary Gaussian extension counts above its smallest space, then use the flag-to-gamma rule. For one pencil take normals (1,t) at consecutive residues: a subset of size h has rank min(h,2). For two pencils use disjoint coordinate pairs, so the two ranks add. For evaluation normals (1,t,…,t⁵) at consecutive residues, the rank is min(h,6). Thus all sums group by subset sizes.",
    "progress_signal": "At rank six, disc(C) is at most quadratic in each pencil size and of degree at most ten in the number of evaluation hyperplanes. Isolate its negative integer ranges subject to the deletion bound; use square-free Sturm counts at higher ranks. A successful certificate specifies the pencil sizes or evaluation count as well as q and r."
  },
  {
    "idea": "Test rank-six restrictions to the union of k hyperplanes of one pencil, retaining their common flat, for primes p and 2≤k≤p+1.",
    "why": "This is distinct from deleting complementary pencil hyperplanes, which removes the common flat. It is a cheap remaining check: 15 types and one quadratic minimization per prime.",
    "compute": "Project F_p^6 onto its last two coordinates and retain points mapping to zero or to one of the first k directions in (0,1,…,p−1,∞). Type a subspace by (w,j)=(dimension,image dimension). The number of (u,i) flats inside it is c(j,i)[w−j choose u−i]_p p^(i(w−j−u+i)), with invalid dimensions zero, where c(j,i)=[j choose i]_p except c(2,1)=k. Use these lower-flat counts in the incidence-matrix rule to get H* and its reciprocal gamma quadratic C.",
    "progress_signal": "A descending flag takes the image-dimension step 2→1 at most once, so disc(C) is at most quadratic in k. Its integer minimum needs only the endpoints and, for an interior convex minimum, the integers bracketing the vertex. A negative minimum gives (p,k,C,disc(C)); a nonnegative one excludes every k at that prime."
  }
]
