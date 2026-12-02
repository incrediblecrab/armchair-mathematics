[
  {
    "idea": "Decide the entire family of rank-six truncations of PG(3,q) ⊕ PG(3,q²).",
    "why": "The two geometries give different weights to intervals of the same rank, and one univariate polynomial of degree at most 36 decides every prime power q. This is the cheapest whole-family test among the asymmetric candidates.",
    "compute": "Use the following typed incidence inversion throughout. Let Z_uv count type-u flats below a fixed type-v flat, or consistently count type-v flats above a fixed type-u flat. Set Z(t)_uv=t^(r(v)−r(u))Z_uv on comparable types and C=(xZ(−x)−Z(−1))/(x−1). The definitions give H*=(C⁻¹Z(−x))_{0,top}, since the dual kernel is Z(−x)⁻¹Z(−1). Here the proper types are (i,j) with i,j≤4 and i+j<6. Below (a,b), the multiplicity is [a choose i]_q[b choose j]_{q²}, using Gaussian binomials. Use (4,4) for counts below the top but assign it rank 6.",
    "progress_signal": "Throughout, write H*=(1+x)^(r−1)g(x/(1+x)²). Here g=a+bt+ct². By gamma positivity, failure is equivalent to D=b²−4ac<0. Isolate the negative-sign intervals of D(q): a prime power in one, together with its exact (a,b,c), certifies failure; if none occurs, the entire family passes."
  },
  {
    "idea": "Test U_{2,n} ⊕ PG(s−1,q) for s=7,8 and n≥3, starting with powers of two for q.",
    "why": "These are the strongest root-collision candidates: as n and q grow together, the normalized limiting H* has a root at −1 of multiplicity four for s=7 and five for s=8. The collision is not a witness, but two independent parameters perturb it.",
    "compute": "Use types (a,b) of rank a+b, with 0≤a≤2 and 0≤b≤s. The lower multiplicity of (i,j) in (a,b) is [a choose i]_{n−1}[b choose j]_q: the only nontrivial line count is [2 choose 1]_{n−1}=n. Typed inversion gives the quartic-or-lower g on just 24 or 27 states. Its coefficients are affine in n.",
    "progress_signal": "At fixed q, isolate the sign intervals in n of the principal minors of the 4-by-4 Bézout matrix with coefficient polynomial (g(u)g′(v)−g(v)g′(u))/(u−v). A negative principal minor at an integer n≥3 certifies nonreal roots. Report (s,q,n), g, and the minor; this test also handles repeated roots without mistaking a collision for failure."
  },
  {
    "idea": "Delete m hyperplanes of one pencil from PG(6,p), for p prime and 1≤m≤p−1.",
    "why": "Only one row of an 8-by-8 matrix depends on m. The boundary m=p−1, where just two directions survive modulo the pencil intersection, is particularly cheap to decide for all primes at once.",
    "compute": "Delete the points on v₁=a v₂ for a=0,…,m−1. Write G(i,j)=[i choose j]_p, zero for invalid indices. The upper-count matrix has Z₀₀=1, Z₀ⱼ=G(7,j)−mG(6,j)+(m−1)G(5,j) for j>0, and Zᵢⱼ=G(7−i,j−i) for 1≤i≤j. Apply typed inversion directly to the matroid lattice. The coefficients of its cubic g are affine in m.",
    "progress_signal": "First isolate the sign of disc(g) on m=p−1 as a polynomial in p. Then, at fixed p, isolate its negative intervals as a polynomial of degree at most four in m. An admissible (p,m) with exact negative cubic discriminant is a witness; test the actual degree wherever the leading coefficient vanishes."
  },
  {
    "idea": "Decide the five marked rank-six reflection families for every phase order m≥2.",
    "why": "Marking coordinates produces different contractions at the same rank. Despite unbounded m, eleven exact evaluations per marking count suffice for a whole-family decision.",
    "compute": "Take the complex vector matroid on e_i−ζ^a e_j for 1≤i<j≤6 and 0≤a<m, plus e₁,…,e_k, where ζ is a primitive mth root and 1≤k≤5. For upper transitions from b surviving coordinates, choose a zero set A that is empty, a marked singleton, or of size at least two. Partition the remainder into j blocks; its multiplicity is m^(b−|A|−j) and the rank increment is b−j. If A is nonempty mark all surviving blocks; otherwise mark merged blocks and blocks containing an old mark. Aggregate by surviving and marked counts for typed inversion.",
    "progress_signal": "Each proper flag contributes degree at most five in m, so the quadratic-gamma discriminant D_k has degree at most ten. Interpolate at m=2,…,12 and Sturm-isolate its negative intervals. An integer in one gives an exact (k,m,g) witness; absence of such integers for all five k excludes the family."
  },
  {
    "idea": "Test point parallel connections of PG(2,q) with PG(3,Q), and of PG(3,q) with PG(3,Q).",
    "why": "Flats through the common point and flats missing it have different flag counts. One small table handles both the rank-six quadratic test and the rank-seven cubic test. Start with q=2 to make Q the only variable.",
    "compute": "Use type (e,a,b), where e indicates containment of the common point, the local vector ranks are e+a and e+b, and the matroid rank is e+a+b. The multiplicity of (f,i,j) below (e,a,b) is [a choose i]_q[b choose j]_Q q^((e−f)i)Q^((e−f)j) for coordinatewise feasible indices. Apply typed inversion at tops (1,2,3) and (1,3,3), respectively: 24 and 32 states.",
    "progress_signal": "At fixed q isolate negative discriminant intervals in Q, checking degree drops separately. For rank six test independent prime powers Q; for the proposed rank-seven representable family test Q=q^m. A negative quadratic or cubic discriminant at an admissible pair certifies failure."
  },
  {
    "idea": "Adjoin free points to projective geometries in ranks six and seven.",
    "why": "This perturbs projective roots approaching −1 with Boolean intervals. In rank six, n comparable to q is a motivated first search scale, and a symbolic test costs no more flat types than testing a single n.",
    "compute": "Truncate PG(r−1,q) ⊕ U_{n,n} to rank r, for r=6,7. Proper types (i,j) have rank i+j<r and j≤n. Their multiplicities below (a,b) are [a choose i]_q binom(b,j); use (r,n) for counts below the rank-r top. Apply typed inversion and extract g. At fixed q all parameter dependence enters through binom(n,j) with j≤r−1.",
    "progress_signal": "In rank six isolate D(q,n)<0 in n; its degree in n is at most ten. In rank seven use the cubic discriminant and check degree drops. Intersect negative intervals with admissible integers rather than stopping at a cutoff in n."
  },
  {
    "idea": "Sweep complete-graph cycle matroids M(K_N) from N=9 upward.",
    "why": "This is the cheapest growing-rank scan. N=8 already supports the conjecture: g₈(t)=5040+147518t+416724t²+85680t³ has signs −,+,−,+ at −∞,−1,−1/4,0, certifying three negative roots.",
    "compute": "Let c(k,j) be unsigned Stirling numbers of the first kind and B_d=x+⋯+x^(d−1), with B₁=0. Compute T₁=1, T_k=Σ_{j<k}c(k,j)B_{k−j}T_j, then H*_N=Σ_{k=1}^N c(N,k)T_k. Here c(k,j) sums absolute Möbius weights over j-block coarsenings of a k-block partition; the initial step has no B factor. Running coefficient sums compute all cases through N in O(N³) integer operations.",
    "progress_signal": "Extract g_N using rank N−1 and set S=g_N/gcd(g_N,g_N′). Report the first N, exact g_N, and Sturm variations with V(−∞)−V(0)<deg S. Each negative gamma root lifts to two negative reciprocal roots of H*; any remaining factor at −1 is harmless."
  },
  {
    "idea": "Test two rank-six page constructions with a common direction space, using one counting routine.",
    "why": "These compare flats supported on a single geometry with Boolean flats using separate pages. Start with three or four pages in the central-space model: the five-page Boolean contribution is then absent.",
    "compute": "In F_q^c ⊕ F_q^n take all columns (w,e_i), w∈F_q^c, and truncate to rank six. For c=4 include all projective points of the central space and take n≥3; for c=2 omit the central points and take n≥5. A proper type (d,a) uses a pages and has direction dimension d, hence rank d+a. The multiplicity of (h,i) below it is [d choose h]_q binom(a,i)q^((d−h)i). Without central points exclude types with a=0 except the bottom. For counts below the top use (c,n), with assigned rank six.",
    "progress_signal": "Apply typed inversion and isolate the quadratic-gamma discriminant in q at fixed n, or in n at fixed q. Its degree in n is at most ten in both models. A negative integer specialization must identify which model was used as well as (q,n)."
  },
  {
    "idea": "Truncate two projective geometries meeting in a projective line to rank six.",
    "why": "The two side dimensions control the populations of same-rank flats independently. This is costlier than the one-parameter truncation, but fixed dimension differences reduce the search to exact univariate decisions.",
    "compute": "Take the projective points in (W⊕A)∪(W⊕B), with dimensions dim W=2, dim A=m, dim B=n and m,n≥5. A proper flat has type (k,a,b): intersection dimension k in W and projection dimensions a,b on the sides. Its rank is k+a+b. The lower multiplicity of (h,i,j) is [k choose h]_q[a choose i]_q[b choose j]_q q^((k−h)(i+j)); the power counts independent lifts on the two sides. Use (2,m,n) for counts below the truncated top.",
    "progress_signal": "At fixed q the discriminant has total degree at most ten in X=q^m,Y=q^n, since a proper type has a+b≤5. By symmetry take n=m+c with c≥0 and isolate D(X,q^cX)<0. A negative interval containing q^m for m≥5 yields an explicit certificate."
  },
  {
    "idea": "Search pure projective geometries PG(r−1,q) at small field orders and increasing rank.",
    "why": "Only one state per rank is needed, but the large-q limit favors the conjecture: at fixed r the scaled gamma polynomial tends to the matching generating polynomial of a path, with simple negative zeros. Prioritize small q rather than a large-field sweep.",
    "compute": "Set H₀=1 and H_n=Σ_{d=1}^n [n choose d]_q H_{n−d} ∏_{i=1}^{d−1}(q^i x−1). The product is exactly the reduced sign-twisted reversed characteristic kernel of a rank-d subspace interval. Extract g_r and specialize at prime powers q≥2.",
    "progress_signal": "Use the squarefree Sturm test on (−∞,0). To settle a fixed rank for all q, isolate the real zeros of the leading coefficient and discriminant in q, count once per complementary interval, and test exceptional prime powers separately. A failing specialization needs (r,q), the exact g_r, and the endpoint variations."
  }
]
