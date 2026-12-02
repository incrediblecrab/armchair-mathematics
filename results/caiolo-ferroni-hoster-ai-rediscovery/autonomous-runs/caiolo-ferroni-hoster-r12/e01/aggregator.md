[
  {
    "idea": "1. Test PG(d−1,q) ⊕ U_{2,m} for d=7 first, then d=5, with q a prime power and m≥2.",
    "why": "The rank-nine case has a specific failure mechanism at low cost: as q,m grow, H*/(q²¹(m−1)) tends to (1+x)⁴((1+x)⁴+13x(1+x)²+15x²). The fourfold zero at −1 could split into nonreal pairs. Only 24 flat types are needed; the rank-seven comparison needs 18.",
    "compute": "A common exact rule for the searches below is A_k=(−1)^k(1+x+⋯+x^k), Z_k=(−x)^k. Then H*=A⁻¹Z by the defining incidence inverse: the twisted reverse kernel is Z⁻¹S with S_k=(−1)^k, and A=(S−xZ)/(1−x). On flat types, multiply each A_k and Z_k by the number of containing flats of the upper type per fixed lower flat, using rank gap k and zero for impossible transitions. Here that count from (i,j) to (u,v) is [d−i:u−i]_q [2−j:v−j]_{m−1}, using Gaussian binomials. Take the bottom-to-top entry and extract G from H*=(1+x)^{r−1}G(x/(1+x)²), where r=d+2.",
    "progress_signal": "At explicit q,m, report G and the Sturm variation drop on (−∞,0) for Q=G/gcd(G,G′). A drop below deg Q certifies failure: G has nonnegative coefficients and positive constant term, and every negative gamma root lifts to two negative real x-roots. Use this count for the quartic; its discriminant alone can miss two nonreal pairs."
  },
  {
    "idea": "2. Compare a rank-seven point 2-sum of PG(3,q) and PG(3,s) with the rank-six parallel connection of PG(2,q) and PG(3,s).",
    "why": "Deleting the shared point in the 2-sum changes H* by a subtraction that need not preserve real-rootedness. Two independently variable field orders test this effect with only 31 types after deletion, versus 24 for the parallel connection.",
    "compute": "Identify a point p in the two factors; retain it for the parallel connection and delete it for the 2-sum. For the latter take q,s powers of two. Types (i,j,e) record component dimensions and membership of p, with rank i+j−e. Deletion removes just (1,1,1). Use the A⁻¹Z rule with subflat counts instead of superflat counts throughout. In a factor of order t, for lower dimension i and upper dimension I put B=[I:i]_t, C=[I−1:i−1]_t, zero outside range. The count is B, C, B−C, or 0 for lower/upper membership (0,0), (1,1), (0,1), or (1,0). Multiply the two factor counts.",
    "progress_signal": "Fix q=2 first and isolate the negative intervals of the gamma discriminant in s. Report an admissible s, G, and its negative discriminant: the actual gamma degree is at most three for the 2-sum and two for the parallel connection. Degree zero or one passes."
  },
  {
    "idea": "3. Delete a rank-s projective flat from PG(r−1,q), including s=0 as the undeleted control.",
    "why": "One recurrence covers the full geometries and all Bose–Burton deletions. Rank seven is particularly cheap: six nontrivial deletion choices, a univariate parameter, and a cubic test. The known positive case (r,s,q)=(5,2,2) supplies a check, not a search target.",
    "compute": "With A and Z as in item 1, set F₀=1 and F_k=Z_k−Σ_{i=1}^k [k:i]_q A_i F_{k−i}. Then H*_{r,s}=F_r+Σ_{i=1}^s [s:i]_q A_i F_{r−i}. Indeed, every surviving nonempty d-flat has the full subspace lattice above it, and deletion removes exactly [s:d]_q possible first d-flats. Thus no subspaces need be listed.",
    "progress_signal": "For r=7 and each s=1,…,6, isolate the negative intervals of disc(G) in q and intersect with the prime powers. This decides a whole rank if none intersect. For growing rank, start at q=2 and use the square-free Sturm test."
  },
  {
    "idea": "4. Test rank-seven truncations of short and long lines through one omitted point.",
    "why": "Longer lines increase the number of transversal flats without increasing the number of whole-line flats on the same supports. This separates two flag contributions with at most 49 types and an unrestricted integer parameter.",
    "compute": "Use rational columns e_i+t e₀ on a short lines (t=0,1) and b long lines (t=0,…,n−1), omitting e₀; take a,b≥1, a+b≥7, n≥3 and truncate to rank seven. Proper types are transversals L(i,j) of rank i+j and nonempty unions W(i,j) of whole lines of rank i+j+1. For a transition to support (u,v), put C=binom(a−i,u−i)binom(b−j,v−j). Superflat counts are C·2^{u−i}n^{v−j} for L→L, C for L→W or W→W, zero for W→L, and one to the top. Apply A⁻¹Z.",
    "progress_signal": "For each fixed a,b, isolate the negative intervals of the gamma discriminant in n, including the tail. An integer n≥3 in such an interval, the resulting G, and its negative discriminant give a certificate rather than a finite-cutoff trend."
  },
  {
    "idea": "5. Test the rank-six and rank-eight Vámos-type four-block matroids with one exceptional spanning pair.",
    "why": "These test a nonrepresentable incidence pattern absent from the geometry families. They cost more per evaluation, but the state space is bounded by 625 regardless of block size, and the rank-eight gamma polynomial is still only cubic.",
    "compute": "For rank r=6 or 8 set f(∅)=0, f(singleton)=4, f(pair)=(r+4)/2 except f({3,4})=r, and f(T)=r for |T|≥3. On disjoint blocks E_i use rank(X)=min_T(f(T)+|X∖⋃_{i∈T}E_i|). For r=6 use arbitrary sizes n_i≥6; for r=8 use (m,m,n,n) with m,n≥5. A flat count vector u has coordinates in {0,1,2,3,n_i}; keep it exactly when adding one element in each possible nonfull coordinate, tested separately, raises rank. For u≤v the superflat count is ∏_i binom(n_i−u_i,v_i−u_i). Apply A⁻¹Z.",
    "progress_signal": "Seek a negative quadratic discriminant at rank six or cubic discriminant at rank eight. In rank eight each gamma coefficient has degree at most six in each of m,n: a descending flag leaves a full block at most once, choosing at most three points. Thus the 7×7 grid {5,…,11}² recovers G exactly for all sizes, not just the sampled matroids."
  },
  {
    "idea": "6. Test rank-six affine geometry over F_q completed at infinity only over F_s, where q=s^m and m≥2.",
    "why": "Only 12 types are required. The normalized polynomial tends to (1+x)⁵ as q grows, but the subfield changes the lower-order coefficients that determine how this multiple root splits.",
    "compute": "In PG(5,q) keep all [1:v] and the points [0:w] with w∈F_s⁵ nonzero. Use types I_i at infinity of rank i and affine types A_j of rank j+1, 0≤i,j≤5. Superflat counts are [5−i:k−i]_s for I_i→I_k, q^{5−j}[5−i:j−i]_q for I_i→A_j, [5−j:l−j]_q for A_j→A_l, and zero for A_j→I_i. Compute H* by item 1 modulo x³. For any rank-six result with first coefficients h₀,h₁,h₂, the gamma discriminant is D=(h₁−5h₀)²−4h₀(h₂−3h₁+5h₀).",
    "progress_signal": "Start with s=2. Isolate negative intervals of D(s,q) in q, then check whether they contain powers s^m with m≥2. A negative value at an arbitrary q not of this form does not count."
  },
  {
    "idea": "7. Truncate PG(3,q) ⊕ PG(3,s) to rank six for independently chosen prime powers q,s.",
    "why": "Truncation introduces a common top above flats with different allocations of rank between the two geometries. This costs just 19 proper types plus the top, even for highly unequal field orders.",
    "compute": "Use proper types (i,j) with 0≤i,j≤4 and i+j<6, of rank i+j. From (i,j) to a proper (u,v) the superflat count is [4−i:u−i]_q [4−j:v−j]_s; from each proper type to the rank-six top it is one. Compute the bottom-to-top entry of A⁻¹Z modulo x³ and form D from item 6. This handles the truncated top directly, without using the untruncated characteristic polynomial there.",
    "progress_signal": "For fixed small q, determine every negative-sign interval of D(q,s) and test for prime powers s. The symmetry D(q,s)=D(s,q) avoids duplicate searches. Report q,s and the exact negative value."
  },
  {
    "idea": "8. Test the rank-six finite-field lift of two lines with their intersection omitted.",
    "why": "Two independently chosen line lengths change the base incidences, while q changes the number of lifts. Despite three parameters, all lengths on one line can be tested at once by minimizing a quadratic.",
    "compute": "For prime q and 2≤m,n≤q, select base points [1:0:i] for 0≤i<m and [0:1:j] for 0≤j<n. Under F_q⁶→F_q³ with kernel K, keep all projective points in K or projecting to a selected point. A type records a=dim(U∩K) and the base flat S spanned by the projection. For each fixed base superflat T≥S, the lift count to kernel dimension b is [3−a:b−a]_q q^{(3−b)(rk T−rk S)}. Group by the seven base types: bottom, two point types, two distinguished lines, cross-pair lines, top. Apply A⁻¹Z with rank a+rk S.",
    "progress_signal": "The base flag counts are 1, m+n, mn+2, and 2mn+m+n, so each gamma coefficient is affine in n at fixed q,m. Minimize the rank-six D over integer n∈[2,q] using the endpoints and integers adjoining any interior quadratic minimum. A negative minimum supplies the explicit triple."
  },
  {
    "idea": "9. Test N(a,b) ⊕ PG(3,q), where N(a,b) is the rank-three truncation of U_{2,a} ⊕ U_{b,b}, a≥3, b≥2.",
    "why": "One factor concentrates incidences on a single long line; the other thickens every line. Unlike the uniform case, real-rootedness of the factors would not by itself settle this product.",
    "compute": "Classify flats of N as bottom, on-line point, outside point, distinguished line, mixed pair, outside pair, or top. Their counts are 1,a,b,1,ab,binom(b,2),1. An on-line point lies on the distinguished line and b mixed lines; an outside point lies on a mixed lines and b−1 outside-pair lines. These incidences determine the superflat counts. Multiply them by [4−i:j−i]_q for the geometry coordinate, apply A⁻¹Z to the 35 product types, and extract the rank-seven gamma cubic.",
    "progress_signal": "At fixed b,q every flag count is affine in a, so the cubic discriminant has degree at most four in a. Exact sign isolation therefore selects all failing integers a≥3, if any, without enumerating line lengths."
  },
  {
    "idea": "10. Use one bicircular-matroid search for both weighted K_{2,4} and the six-cycle with its opposite matching.",
    "why": "These are two graph templates for the same computation. The distinct-prime rational representation proposed for the cycle/matching makes every cycle unbalanced, so it gives the bicircular matroid with a graph loop at each vertex. Tree counting is costlier than dimension-pair recurrences, but 21 evaluations per template suffice.",
    "compute": "Add one graph loop per vertex. Give edges multiplicities m,n by their endpoint on the two-vertex side of K_{2,4}, or by cycle versus matching membership in the second template. A flat chooses a saturated vertex set Z and a partition π of its complement into connected blocks, with one tree per block. Its multiplicity is the product of the weighted spanning-tree counts. Its upper interval is obtained by deleting Z, contracting each block, and retaining one loop per surviving vertex after simplification. Use the top-column recurrence H_G=(−x)^{|V|}−Σ multiplicity·A_{|V|−|π|}H_{G′} over nonbottom flats, with H_empty=1.",
    "progress_signal": "Each gamma coefficient has total degree at most five in m,n: a flag can add at most five tree edges on six vertices. Interpolate on the 21 positive pairs with m+n≤7, then test the resulting rank-six D on positive integer slices. A negative integer evaluation certifies the specified graph, not merely its weighted limit."
  },
  {
    "idea": "11. Extend the complete-graph cycle-matroid search from K₉ upward.",
    "why": "This is the cheapest growing-rank control but has less evidence of a failure mechanism. K₈ already passes: its gamma polynomial 5040+147518t+416724t²+85680t³ has alternating signs at −∞, −1, −1/4, 0. Uniform matroids, including free matroids, need no search because Corollary 6.11 settles them.",
    "compute": "A partition flat with b blocks has exactly S(b,k) coarsenings with k blocks, where S is a Stirling number of the second kind. The common incidence rule therefore simplifies to P₁=1 and P_b=(−x)^{b−1}−Σ_{k=1}^{b−1} S(b,k)A_{b−k}P_k. Then P_n=H* for M(K_n). This uses only block counts, not a list of partitions.",
    "progress_signal": "For each n≥9 extract G in degree parameter r−1=n−2 and apply the square-free Sturm test from item 1. Report the first deficient count with n, G, and both endpoint variations; a full count certifies only that n."
  }
]
