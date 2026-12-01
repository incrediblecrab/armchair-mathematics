[
  {
    "idea": "Test PG(6,q) ⊕ U_{2,n} first, then PG(3,q) ⊕ U_{3,n}.",
    "why": "The rank-nine product has a specific place to look for failure: its leading q^21 gamma term is (n−1)+(13n−6)t+15nt², so four zeros of the leading Chow term coincide at −1. Their splitting at finite q is worth testing. Both products are cheap: they have just 24 and 20 flat types.",
    "compute": "Index flats by their two ranks. Let Z[Y,X] count type-X flats below a fixed Y: multiply the Gaussian binomial for the projective coordinate by the ordinary subset count for the uniform coordinate. In U_{s,n}, a proper rank-j flat has binom(j,i) rank-i subflats; the top has binom(n,i) for i<s and one for i=s. Use the same type recurrence below wherever Z is specified: W[Y,X]=(−1)^d (Z⁻¹)[Y,X], d=r(Y)−r(X); H_0=1 and H_Y=W[Y,0]+Σ_{X<Y} W[Y,X] H_X (x+⋯+x^(d−1)), with the sum of powers zero for d=1. This is Theorem 4.1 grouped by penultimate flat. Extract G from H_top=(1+x)^(r−1)G(x/(1+x)²).",
    "progress_signal": "At fixed prime power q, the rank-nine quartic G is affine in n. Isolate the zeros in n of its Hermite principal minors to test every integer n≥3. Report q,n,G and a negative principal minor, or an exact square-free Sturm count below the degree on (−∞,0). For the rank-seven product, a negative cubic discriminant suffices; test n≥4. The limiting collision alone is not a certificate."
  },
  {
    "idea": "Search the rank-six, seven and eight Vámos block expansions with one interpolation algorithm.",
    "why": "These families allow four block sizes to vary independently while five deficient block pairs overlap. Start at rank six: only 36 exact evaluations are needed to recover its gamma polynomial for all block sizes, and the failure test is quadratic.",
    "compute": "On subsets I of four block indices let v be 0 on ∅, 2 on singletons, 3 on pairs other than {3,4}, and 4 otherwise. Use f(I)=v(I)+|I∩{1,2}|, min(7,v(I)+|I|), or 2v(I), respectively. For block occupancies k set R(k)=min_I(f(I)+Σ_{i∉I}k_i). Test flat types k_i∈{0,…,f({i})−1,n_i}, retaining k iff adding one in any nonfull coordinate raises R. Use Z[k,l]=∏_i binom(k_i,l_i) on retained types. A descending chain leaves each full block at most once, so the gamma coefficient degrees in n_i are bounded by (2,2,1,1), (2,2,2,2), or (3,3,3,3).",
    "progress_signal": "Interpolate on {4,5,6}²×{4,5}², {3,4,5}⁴, or {4,5,6,7}⁴, respectively, then test highly unequal sizes without recomputing flats. A tuple, its exact gamma polynomial, and a negative quadratic or cubic discriminant certify failure. Positive grid values alone do not rule out larger tuples."
  },
  {
    "idea": "Vary the number of exceptional hyperplanes in rank-seven paving matroids.",
    "why": "Only flags passing through rank six change. For each prime p and 7≤m≤p, a polynomial of degree at most four tests all p⁶+1 choices of the hyperplane count. Skip k=0 as a candidate: it is uniform, and Corollary 6.11 already covers all uniform matroids, including free matroids.",
    "compute": "On {0,…,m−1}×F_p take the first k graphs of degree-at-most-five polynomials in lexicographic coefficient order. The bases are the seven-sets contained in no selected graph; distinct graphs meet in at most five points. There are k size-m hyperplanes and binom(mp,6)−k binom(m,6) size-six hyperplanes. Count flags below rank six as nested subsets; for flags using rank six, sum the nested-subset counts inside these two hyperplane classes. For this and the other flag computations, Theorem 4.9 gives β(D)=Σ_{T⊆D}(−1)^(|D|−|T|)f(T) and G(t)=Σ_S β({1,…,r−1}∖S)t^|S|, where S ranges over nonconsecutive subsets of {1,…,r−2} and f(∅)=1.",
    "progress_signal": "The cubic gamma coefficients are affine in k. Isolate the negative intervals of disc(G) and check whether any contains an integer 1≤k≤p⁶. Such a k, its cubic, and its exact negative discriminant are a certificate; otherwise that entire (p,m) slice passes."
  },
  {
    "idea": "Unify the one-pencil searches by varying rank, retained directions, and whether the pencil axis is retained.",
    "why": "In rank six, deleting t pencil hyperplanes is exactly the affine-layer proposal with h=p+1−t retained directions and the axis omitted. Keeping the axis gives a different matroid. One flag computation covers both and the rank-seven omitted-axis proposal.",
    "compute": "In F_p^r project onto F_p², retain points over h specified directions, 2≤h≤p+1, and include or omit the projective points of the kernel as specified. Take r=6 for either axis choice, or r=7 with axis omitted. A flat type (s,u) records kernel-intersection and image dimensions, of rank s+u. If the axis is omitted, discard positive-rank types with u=0. Below (s,u), the multiplicity of a feasible (a,b) is [s:a]_p p^(b(s−a)) times h if (u,b)=(2,1), and times 1 otherwise; brackets are Gaussian binomials. Multiply these counts down flags and apply the flag formula. A chain crosses from image dimension two to one at most once, so each gamma coefficient is affine in h.",
    "progress_signal": "At each p the rank-six discriminant is at most quadratic in h: test the endpoints and, for an interior minimum, the integers flanking its vertex. The rank-seven discriminant is at most quartic: isolate its negative intervals. Report the axis choice as well as r,p,h,G and the exact negative discriminant."
  },
  {
    "idea": "Truncate PG(6,q) ⊕ U_{n,n} to rank seven, starting near n=q³.",
    "why": "The 28 proper flat types mix Boolean and projective interval weights. At n=q³, the terms selecting two and three Boolean factors in the constant coefficient tie at order q²⁴. This identifies a parameter regime to test without treating the tie as root evidence.",
    "compute": "Proper types are (i,j) with i+j≤6. Below (i,j), type (a,b) has multiplicity [i:a]_q binom(j,b); below the new top it has multiplicity [7:a]_q binom(n,b). Add the top diagonal entry 1 and apply the type recurrence. Only the top row depends on n, so each cubic gamma coefficient has degree at most six in n.",
    "progress_signal": "For fixed prime power q, isolate the negative intervals of the cubic discriminant as a polynomial of degree at most 24 in n. Intersect with integers n≥6. This tests the whole slice, not just the suggested scaling n=q³."
  },
  {
    "idea": "Test two projective geometries glued at a point, comparing deletion with truncation.",
    "why": "The field sizes vary independently, while the shared point constrains flags in both components. Both proposals have rank six and use the same subspace counts, but deleting the shared point and truncating the top are distinct operations.",
    "compute": "First take the parallel connection of PG(2,q) and PG(3,s) and delete the marked point. Flat types record the two vector dimensions and their common marked-point membership; remove just the singleton marked flat. Second, take two projective 3-spaces of orders q=2^a and s=2^b in coordinate spaces meeting on the marked line over the algebraic closure of F₂. Keep the point and truncate to rank six: retain types of rank at most five plus the new top. Before truncation the rank is i+j−c for membership bit c. Build Z by multiplying the two wing counts: in a marked d-space, [d−1:k−1] subspaces of dimension k contain the point and [d:k]−[d−1:k−1] avoid it; in an unmarked space all [d:k] avoid it. Use each wing's own field size.",
    "progress_signal": "Compute G=A+Bt+Ct² and isolate the negative intervals of B²−4AC in s for fixed q. Intersect with prime powers for the deletion construction or powers of two for the truncation. An admissible pair and its negative discriminant certify failure."
  },
  {
    "idea": "Use rank-only upper-interval counts for a deleted projective flat or two deleted pencils.",
    "why": "These restrictions change the lowest member of a flag but leave every interval above a nonempty flat a full subspace lattice. The single-flat search has only four univariate field-size tests; the two-pencil search also allows unequal pencil sizes.",
    "compute": "For PG(6,q) minus a fixed m-dimensional vector subspace, 2≤m≤5, the number of rank-j flats is N_j=[7:j]_q−[m:j]_q for j>0. For the rank-six two-pencil case over F_p, p≥5, delete the kernels of forms e₁+t e₂ for 0≤t<a and e₃+t e₄ for 0≤t<b, with 2≤a≤p−3 and b=p−1−a. Put c(m)=(1,−m,m−1). Inclusion–exclusion gives N_j=Σ_{i,l=0}² c_i(a)c_l(b)[6−i−l:j]_p. In either family, count a flag of ranks t₁<⋯<t_k by N_{t₁}∏_i[r−t_i:t_{i+1}−t_i], then apply the flag formula.",
    "progress_signal": "For a single deleted flat, isolate the negative intervals of the cubic discriminant in q and check for prime powers; the prime-field m=5 case overlaps the omitted-axis pencil with all directions retained. For two pencils, minimize the quadratic-gamma discriminant as a polynomial of degree at most four in a by testing endpoints and integers flanking interior critical points."
  },
  {
    "idea": "Decide all rank-seven truncations of M(K_{3,n}) with one univariate discriminant.",
    "why": "This graphic family has different restriction intervals at the same rank, yet any proper flat touches at most six right vertices. A single finite enumeration therefore covers every n≥6, including the unbounded tail.",
    "compute": "The independent sets are forests of size at most seven. For each nonempty proper rank set T⊆{1,…,6} and b≤6, count flags of flats of M(K_{3,b}) with ranks T whose largest flat touches all b right vertices. Call the count C_b(T). Each nontrivial connected block contributes at least its number of right vertices to rank, so the exact flag count is f_n(T)=Σ_b binom(n,b)C_b(T). Apply the flag formula to obtain the cubic G_n.",
    "progress_signal": "Its discriminant has degree at most 24 in n. Exact real-root isolation followed by integer interval tests either gives n,G_n and a negative discriminant or rules out this entire graphic family."
  },
  {
    "idea": "Continue complete-graph cycle matroids at K₉, not K₈.",
    "why": "This is a cheap higher-rank scan with an exact baseline. For K₈ the gamma polynomial is 5040+147518t+416724t²+85680t³; its signs at −5, −1, −1/10 and 0 are −,+,−,+, certifying three negative roots.",
    "compute": "Let c(b,k) be an unsigned Stirling number of the first kind: it sums absolute Möbius weights over k-block coarsenings of a b-block partition. Set T₁=1 and T_b=Σ_{k=1}^{b−2}c(b,k)(x+⋯+x^(b−k−1))T_k for b≥2. The initial Möbius step has no x-weight, giving H_n=Σ_{b=1}^n c(n,b)T_b. Extract G_n using exponent n−2 in the gamma expansion.",
    "progress_signal": "For Q=G_n/gcd(G_n,G_n′), report n,G_n and Sturm endpoint signs if V_Q(−∞)−V_Q(0)<deg Q. A full count clears that n only."
  },
  {
    "idea": "Scan pure projective geometries PG(r−1,q) at small field size first.",
    "why": "The recurrence needs only one state per rank. This is lower priority as a counterexample search: at each fixed rank the rescaled gamma polynomial tends to the matching generating polynomial of a path on r−1 vertices, whose simple negative zeros imply that sufficiently large fields pass.",
    "compute": "Start with r≥5 and q=2. On a rank-d interval, reversing and sign-twisting the characteristic polynomial and dividing by x−1 gives B_d=∏_{i=1}^{d−1}(q^i x−1). Compute H₀=1 and H_j=Σ_{d=1}^j[j:d]_q B_d H_{j−d}, then extract G_r. To cover all q at a chosen rank, isolate the discriminant zeros of the rescaled polynomial q^(−binom(r,2))G_r(qt) in u=1/q, 0<u≤1/2.",
    "progress_signal": "Use one exact root count per complementary interval and check admissible discriminant zeros separately. A counterexample requires an explicit prime power q, rank r, and a square-free Sturm deficit for G_r; a repeated root or a failure at a non-prime-power specialization does not suffice."
  }
]
