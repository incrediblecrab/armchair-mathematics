[
  {
    "idea": "Search projective pencils first: in F_q^r retain the projective points whose last two coordinates are nonzero as a pair and lie in one of h selected directions, with q prime and 2 ≤ h ≤ q+1.",
    "why": "This merges the punctured-pencil, deleted-hyperplane, and parallel-affine-slice proposals. In rank 6, all direction counts at a given q reduce to minimizing one quadratic in h; no flats need to be listed.",
    "compute": "A useful evaluator throughout this list is H=(B⁻¹D)_{bottom,top}. With rows lower and columns upper, let N_ij consistently count upper flats above a fixed lower flat, or lower flats below a fixed upper flat. For rank difference d, set B_ij=N_ij(−1)^d(1+x+⋯+x^d) and D_ij=N_ij(−x)^d; this is the defining kernel inversion after clearing 1−x. Here use upper counts. Above the bottom there are N_k=q^(2k)[r−2 choose k]_q+h q^(k−1)[r−2 choose k−1]_q flats of corank k for 1≤k<r, and N_0=1. Above any nonbottom flat of corank d the counts are [d choose k]_q.",
    "progress_signal": "In rank 6 write H=(1+x)^5(A+Bz+Cz²), z=x/(1+x)². The coefficients are affine in h, so test Δ=B²−4AC at the endpoints and the integers bracketing any interior minimum. An admissible (q,h) with exact Δ<0 certifies failure. In rank 7 the analogous cubic discriminant is at most quartic in h."
  },
  {
    "idea": "Test PG(6,q) ⊕ U_{2,m+1}, with q a prime power and m≥2.",
    "why": "This has the clearest root collision at low computational cost: the normalized rank-9 polynomial tends to (1+x)^8+13x(1+x)^6+15x²(1+x)^4. Four roots meet at −1, and just 24 states determine whether they leave the real axis at finite parameters.",
    "compute": "Put u=1/q, v=1/m and L_d=x+⋯+x^(d−1). For 0≤a≤7, 0≤b≤2 compute h[a,b]=1+Σ [a choose i]_u [b choose j]_v L_d h[i,j], summing over i≤a, j≤b, d=a+b−i−j≥2. Then h[7,2]=H/(q^21 m). Extract the quartic-or-lower G from h[7,2]=(1+x)^8G(x/(1+x)²); its coefficients are affine in v.",
    "progress_signal": "Report q,m, the specialized G, and a Sturm count on (−∞,0) smaller than deg(G/gcd(G,G′)), counting the square-free part. G has positive constant term and nonnegative coefficients, so this is decisive. The limiting collision itself is not a counterexample."
  },
  {
    "idea": "Compare the parallel connection of PG(2,q) and PG(3,s) at a point with its 2-sum, obtained by deleting that point.",
    "why": "The two rank-6 searches differ by a single flat type. Independent field sizes test unequal densities, and the same computation gives a quadratic root test for both matroids.",
    "compute": "Use types (c,a,b), with c indicating containment of the common point, 0≤a≤2, 0≤b≤3, and rank c+a+b. Keep all 24 types for the parallel connection; omit (1,0,0) for the 2-sum. Below a fixed (c,a,b), the count of coordinatewise smaller (d,i,j) is [a choose i]_q [b choose j]_s q^((c−d)i)s^((c−d)j). Apply B⁻¹D modulo x³. From h_i=[x^i]H obtain A=h_0, B=h_1−5A, C=h_2−3h_1+5A.",
    "progress_signal": "At fixed q, isolate the negative-sign intervals of B²−4AC as a polynomial in s. A prime power s in such an interval gives the explicit matroid and certificate; specify whether the common point was retained."
  },
  {
    "idea": "Test rank-7 truncations of PG(3,q) ⊕ N, with N equal to PG(3,s), U_{4,n}, or the free matroid on n≥4 elements.",
    "why": "One small incidence calculation covers all three proposals. Unlike truncating a Boolean lattice alone, truncating these products couples projective and second-factor flag counts at a new top.",
    "compute": "Keep pairs of factor-flat ranks (i,j) with i+j≤6 and adjoin a rank-7 top. For the lower counts in B⁻¹D, multiply the two factor subflat counts, using the whole factors for the top. Projective counts are Gaussian binomials; free counts are ordinary binomials; below the whole U_{4,n} there are binom(n,j) proper rank-j flats. Form the genuine cubic R from H=x³R((1+x)²/x). Its coefficients are the reversed, nonnegative gamma coefficients.",
    "progress_signal": "Disc(R)<0 at explicit parameters is necessary and sufficient: every nonpositive real root of R lifts to negative real roots of H. At fixed q, one exact sign chart tests all n in either integer family; for the two geometries, the ray s=q^k gives a univariate test for each fixed k."
  },
  {
    "idea": "Search the rank-7 and rank-8 Vámos-type block expansions with one exceptional block pair.",
    "why": "These probe nonrepresentable flag patterns. Despite independently variable block sizes, the rank-7 family needs only 81 interpolation points, and the rank-8 family only 16.",
    "compute": "On blocks A,B,C,D use polymatroid ranks (singleton, ordinary pair, CD, triple or larger)=(3,5,6,7) or (4,6,8,8), with empty rank zero. Give X rank min_J(g(J)+|X outside the blocks in J|). Encode each block by a partial count below its singleton rank or by 'whole'; retain a type if adding any missing point raises rank. Lower incidence counts are products of binomials of block counts. Compute H by B⁻¹D. A chain leaves a whole block at most once when descending, so interpolate on {3,4,5}⁴ in rank 7, or use sizes (m,4,n,4) with (m,n) in {4,5,6,7}² in rank 8.",
    "progress_signal": "Write H=(1+x)^(r−7)x³R((1+x)²/x). A negative cubic discriminant at explicit block sizes certifies failure. After interpolation, fixing all but one size gives an exact sign chart in the remaining size, including its unbounded tail."
  },
  {
    "idea": "Test the rank-7 gain-graph matroids of K_{3,4} for every integer group order m≥1.",
    "why": "Seven integer evaluations determine the whole search. Unlike the complete-graph Dowling case, different contractions produce different graphs, so corank alone does not determine the interval.",
    "compute": "On a graph J use e_i and e_i−g e_j for edges ij and all m-th roots of unity g. Enumerate a zero vertex set Z and a partition π of the remaining vertices into connected blocks. The corresponding flats have rank d=|V(J)|−|π|, multiplicity m^(d−|Z|), and simplified contraction J′ obtained by deleting Z and contracting the blocks. Starting at H_empty=1, compute H_J=(−x)^|V(J)|−Σ m^(d−|Z|)(−1)^d(1+x+⋯+x^d)H_J′ over d>0. Its degree in m is at most six for K_{3,4}.",
    "progress_signal": "Interpolate at m=1,…,7 and form H=x³R((1+x)²/x). Isolate the negative-sign intervals of Disc(R), of degree at most 24 in m. An integer in one gives a certificate; if none contains an admissible integer, the entire family is excluded."
  },
  {
    "idea": "Search cyclic Dowling matroids Q_r(C_m), including the complete-graph search as the m=1 specialization Q_r(C_1)=L(M(K_{r+1})) at the lattice level.",
    "why": "This is the cheapest high-rank sweep: only one state per corank is needed. The supplied K₈ and (r,m)=(5,3),(7,3) cases support the conjecture, so prioritize larger ranks and untested orders rather than repeating them.",
    "compute": "Use the vectors e_i and e_i−g e_j for all i<j and all m-th roots g. Set c(i,k)=[y^k]∏_{j=0}^{i−1}(y+1+jm), T_0=1, T_i=Σ_{k≤i−2}c(i,k)(x+⋯+x^(i−k−1))T_k. Then H_r=Σ_k c(r,k)T_k. For complete graphs continue at K₉; for m≥3 the same recurrence works symbolically in m.",
    "progress_signal": "For a specified r,m, give the gamma polynomial and its square-free Sturm count. To cover all orders at a fixed rank, form the Newton-sum Hermite matrix of H_r and isolate the signs of its principal minors in m after clearing positive denominators. A negative minor at an integer order is an exact certificate."
  },
  {
    "idea": "Test PG(8,2^k) ⊕ V₈ for k≥1, with V₈ the rank-4 Vámos matroid.",
    "why": "This combines a nonrepresentable factor with a fourfold limiting root at −1. It costs more than the rank-9 product, but a single univariate computation can decide every k.",
    "compute": "Use the eight elements in pairs A,B,C,D, excluding AB, AC, AD, BC, BD from the four-element bases, where each excluded symbol denotes a union of pairs. On the 79 flats compute m(G,F)=|μ(G,F)|. Put u=2^(−k) and compute h(a,F)=m(0,F)+Σ [a choose i]_u m(G,F)(x+⋯+x^(d−1))h(i,G) for i≤a, G≤F, d=a−i+rk(F)−rk(G)≥2. Then h(9,E)=u^36 H. Form the sextic R_u from h(9,E)=x⁶R_u((1+x)²/x).",
    "progress_signal": "Isolate the sign intervals of the principal minors of the 6×6 Newton-sum Hermite matrix of R_u on 0<u≤1/2, including endpoints. A negative minor at u=2^(−k) certifies that specific matroid; a negative interval containing no such dyadic point does not."
  },
  {
    "idea": "Test the rank-6 bicircular matroid of the five-rim wheel with p copies of each spoke and q copies of each rim edge, p,q≥2.",
    "why": "Spoke and rim multiplicities affect different flags, while the root test is only quadratic. The main cost is filtering 3^10 candidate types, done once for all multiplicities.",
    "compute": "Encode each edge bundle by 0, one copy, or all copies. Filter flat types on the doubled wheel by requiring every possible increment to raise rank, computed as six minus the number of tree components including isolates. For comparable types, the upper incidence count is p^a q^b, where a,b count spoke and rim coordinates changing from zero to one. Use B⁻¹D and extract the rank-6 gamma quadratic A+Bz+Cz². Each coordinate changes from zero to one at most once per flag, so {2,…,7}² determines all three coefficients by interpolation.",
    "progress_signal": "A specified p,q with exact B²−4AC<0 certifies failure. At fixed q, isolate all negative intervals in p rather than imposing a multiplicity cutoff."
  },
  {
    "idea": "Search pure projective geometries PG(r−1,q) by increasing rank, prioritizing small field orders.",
    "why": "The search is cheap per specialization, but less promising at large q: after resolving the collision at −1, the limiting gamma polynomial has simple negative roots. Thus every fixed rank is safe for sufficiently large q.",
    "compute": "Put t=1/q, P_0=1 and P_n=1+Σ_{d=2}^n [n choose d]_t (x+⋯+x^(d−1))P_{n−d}; this gives P_n=t^binom(n,2)H_n. Extract K_r by P_r=(1+x)^(r−1)K_r(tx/(1+x)²,t). At t=0, K_r(z,0)=Σ_j binom(r−1−j,j)z^j, the matching generating polynomial of a path.",
    "progress_signal": "Isolate the z-discriminant breakpoints in 0<t≤1/2. Test the intervals away from the safe large-field end and any admissible breakpoints. A specific reciprocal prime power t=1/q and a deficient square-free negative-root Sturm count for K_r certify failure."
  }
]
