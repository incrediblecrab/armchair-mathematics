[
  {
    "idea": "Truncate PG(r−1,q) plus n free elements to rank r, starting at r=6 and then r=7.",
    "why": "At rank 6 and fixed n, q⁻¹⁵H*(x) tends to (1+x)⁵. This gives five coincident limiting roots to perturb, yet only 21 proper flat types to compute. Varying n with q tests perturbations that fixed-n searches miss.",
    "compute": "Count flags of internal ranks T by descending from (r,n) through types (a,b) of rank a+b<r. From (c,d) the multiplicity is Gaussian(c,a;q)·binom(d,b). For this and the other flag searches, an exact transform directly from the defining incidence inverse is H*=Σ_T (−1)^(r+|T|+1) f(T)[r−t_k]∏_{i=1}^k[t_i−t_{i−1}+1], where T={t₁<⋯<t_k}, t₀=0 and [j]=1+x+⋯+x^(j−1). Extract Γ from H*=(1+x)^(r−1)Γ(x/(1+x)²).",
    "progress_signal": "For fixed q, isolate the negative intervals of disc(Γ) in n: its degree in n is at most 10 at rank 6 and 24 at rank 7. An admissible integer in such an interval, its exact quadratic or cubic Γ, and the negative discriminant certify failure. The limiting collision alone does not."
  },
  {
    "idea": "Test the rank-nine product PG(6,q) ⊕ U₂,ₙ, with q a prime power and n≥3.",
    "why": "Four roots coalesce at −1 in the large-q limit even at fixed n. This tests a different splitting pattern from free extension, with only 24 states and a quartic rather than a high-degree root test.",
    "compute": "Put t=1/q, u=1/(n−1). For 0≤a≤7, 0≤b≤2 compute the Möbius-normalized lower-interval polynomial P[a,b]=1+Σ Gaussian(a,i;t)c[b,j]P[i,j](x+⋯+x^(d−1)), over i≤a, j≤b, d=a+b−i−j≥2. All c[b,j]=1 except c[2,1]=1+u. Write P[7,2]=Σ g_k x^k(1+x)^(8−2k) and form the monic quartic R(z)=Σ g_k z^(4−k).",
    "progress_signal": "For fixed q, isolate sign changes of the principal minors of the 4-by-4 Newton-sum matrix (s_{i+j}) of R. A negative minor at u=1/(n−1), reported with q,n and R, is an exact certificate; all minors nonnegative also handles repeated roots correctly."
  },
  {
    "idea": "Merge the deleted-pencil, retained-pencil, and two-intersecting-line proposals as rank-six truncations of full projective lifts.",
    "why": "Pencil deletion and retention describe the same surviving directions once the common kernel is omitted. Lifting two intersecting lines adds a distinct incidence pattern but uses the same flag calculation. Both tests are at most quadratic in the number of retained directions on the variable line.",
    "compute": "Under a linear projection over F_p retain all projective lifts of selected quotient points. Use either m directions in dimension 2 (2≤m≤p+1, ambient dimension N≥6), or p and m points on two lines in dimension 3 omitting their intersection (2≤m≤p, N=6). Append ambient ranks 0,N to each internal flag. Sum over nondecreasing image and kernel dimensions d_i,k_i with d_i+k_i equal to the ambient ranks and d_i>0 after the bottom. Multiply the projected flag count by ∏ Gaussian(k_{i+1},k_i;p)p^(d_i(k_{i+1}−k_i)). In the pencil the only nontrivial projected count is m; in the two-line case the point, line and incidence counts are p+m, pm+2 and 2pm+p+m.",
    "progress_signal": "The 32 flag counts give Γ=g₀+g₁z+g₂z², affine in m. For each p,N, test g₁²−4g₀g₂ at both endpoints and, for a convex quadratic, the feasible integers bracketing its vertex. This exhausts m rather than sampling it."
  },
  {
    "idea": "Tune transversal hyperplane replacements on seven rational lines through one point.",
    "why": "This changes rank-six hyperplanes while fixing every flat through rank five. The exact perturbation is one fixed cubic times an integer, making it inexpensive to distinguish a potentially failing perturbation from one an actual matroid realizes.",
    "compute": "In Q⁶⊕Qp use p and v_i+(a−s·1_{i=7})p for 0≤a<n, where v₁,…,v₆ are the standard basis and v₇=−Σv_i. At s=−1 the proper restrictions are Boolean B_i with counts binom(7,i)n^i (0≤i≤6), or C_j consisting of p and j whole lines with counts binom(7,j) (0≤j≤5). Inside C_j the corresponding proper counts are binom(j,i)n^i for B_i, i≤j, and binom(j,i) for C_i, i<j. These give the baseline Γ₀ by flag counting. For general s let b=[z^s](1+⋯+z^(n−1))⁷, zero at s=−1. Replacing seven Boolean hyperplanes by one U₆,₇ per transversal gives Γ=Γ₀−b(1+114z+720z²+272z³).",
    "progress_signal": "First isolate the negative intervals of the cubic discriminant as a quartic in b. Count a hit only if n≥2 and an explicit s between −1 and 7(n−1) produces that b; report n,s,b,Γ and its discriminant."
  },
  {
    "idea": "Use one rank-seven flag engine for truncated block products, prioritizing the independently tunable nested truncation.",
    "why": "The nested example has three independent block sizes but needs only 24 evaluations to recover its entire gamma cubic symbolically. The same engine covers the two U₄ blocks, repeated long lines, and the mixed projective-plane example without separate lattice implementations.",
    "compute": "Start with Tr₇(Tr₄(U₂,ₐ⊕U₃,ᵦ)⊕U₄,𝒸), a≥3,b≥4,c≥5. At a direct sum distribute flag ranks coordinatewise; at a truncation keep lower ranks unchanged and force the new top. In U_d,n a chain of distinct subtop ranks 0=v₀<⋯<v_h has weight ∏binom(n−v_{i−1},v_i−v_{i−1}). Interpolate Γ in degrees at most (1,2,3). Apply the same rule to Tr₇(U₄,ₐ⊕U₄,ᵦ), Tr₇(U₂,ₙ^⊕b), and Tr₇(P⊕P⊕Tr₃(U₂,ₙ⊕U₂,ₙ)) with P=PG(2,q). For repeated lines group by the at most six blocks active in a proper flag; for P use its exact point, line and incidence counts.",
    "progress_signal": "Test the cubic discriminant, isolating sign intervals along unbounded integer slices rather than relying on a finite parameter box. A negative exact specialization identifies both the failing construction and its parameters."
  },
  {
    "idea": "Test all cyclic gains on K₃,₄ with all seven coordinate columns included.",
    "why": "Each induced four-cycle contributes a lower interval with reversed reduced factor 1−3x+3x², and its multiplicity grows as m³. That factor alone proves nothing about H*, but the entire one-parameter family can be decided by seven exact evaluations.",
    "compute": "Take columns e_i and e_i−ω^h e_j on the graph edges, with ω primitive of order m and 0≤h<m. On a quotient graph G with a vertices enumerate a zero set Z and a partition of its complement into j connected blocks. The flat multiplicity is w=m^(a−|Z|−j); its upper graph Q deletes Z and contracts the blocks. The defining inverse gives H_G=(−x)^a−Σ w(−1)^d[d+1]H_Q over d=a−j>0, with H_empty=1. Interpolate H at m=1,…,7: its m-degree is at most six because the final step to the empty graph carries no gain choices.",
    "progress_signal": "Isolate the real roots of the gamma cubic's discriminant in m, of degree at most 24. A negative interval containing a positive integer certifies a counterexample after specialization; if none does, this rules out every gain order on this graph."
  },
  {
    "idea": "Interpolate between intermediate and full cyclic Dowling matroids; retain higher-rank full Dowling lattices as the cheap extension.",
    "why": "For the rank-seven complete gain graph, marking k coordinates gives H₇,ₖ=((7−k)H₇,₀+kH₇,₇)/7: a flag can encounter at most one distinct singleton zero set. Thus two endpoint calculations test interior mixtures that need not inherit endpoint real-rootedness. The full rank-five family already supports the conjecture.",
    "compute": "Use order m≥2, all columns e_i−ω^h e_j, and k coordinate columns. Use the zero-set recurrence above on the complete graph, allowing a singleton Z only at a marked coordinate. If Z is nonempty all quotient blocks are marked; otherwise mark blocks of size ≥2 or meeting an original mark. For full Dowling at higher rank use W(a,b)=[v^b]∏_{j=0}^{a−1}(v+1+jm), T₀=1, T_a=Σ_{b<a}W(a,b)(x+⋯+x^(a−b−1))T_b, with an empty sum of powers equal to zero. Then H_r=Σ_b W(r,b)T_b.",
    "progress_signal": "For each k=0,…,7 isolate the negative intervals of the cubic discriminant and test for integers m≥2. In higher rank use an exact square-free Sturm count instead; a discriminant sign alone no longer decides real-rootedness."
  },
  {
    "idea": "Test the two-parameter rank-eight matroid union built from parallel extensions of Vámos.",
    "why": "This probes asymmetric exceptional flats absent from the highly symmetric representable families. It costs more per evaluation, but 25 evaluations recover the full bivariate gamma cubic.",
    "compute": "In Vámos use pairs A,B,C,D with nonbases AB,AC,AD,BC,BD (unions of pairs). Give each label in A,B a class of size m and each in C,D a class of size n, then take the union of two copies of that parallel extension. For profiles c∈{0,1,2}⁸ (empty, singleton, whole), compute R(c)=min_I(2rk_V(I)+Σ_{i∉I}c_i). Keep profiles for which incrementing any entry below 2 raises rank. Count flags upward: a 0→1 transition contributes its class size, other coordinate transitions have weight one. Each class contributes a singleton choice at most once, so interpolate Γ on {2,3,4,5,6}².",
    "progress_signal": "The cubic discriminant has degree at most 16 in each parameter. Isolate negative intervals on asymmetric slices as well as the diagonal; report an integer pair m,n≥2 and its exact negative discriminant."
  },
  {
    "idea": "Truncate to rank six two projective geometries glued along a common flat.",
    "why": "Lines internal to either geometry have q+1 points, while a line joining exclusive points has only two. The overlap dimension varies independently, and there are at most 56 subtop types regardless of ambient dimension.",
    "compute": "In A⊕B⊕C over F_q retain the points of (A⊕C)∪(B⊕C), with positive dimensions a,b,c and a+b+c≥7. Type (p,s,t) records the two exclusive projection dimensions and the common dimension. Its number of subflats of type (i,j,k) is Gaussian(p,i;q)Gaussian(s,j;q)Gaussian(t,k;q)q^((t−k)(i+j)) for coordinatewise smaller types. Descend from (a,b,c) through the requested ranks i+j+k≤5 and transform the resulting flag counts.",
    "progress_signal": "For fixed a,b,c the quadratic gamma discriminant is an integer polynomial in q. Isolate its negative intervals and check for actual prime powers; a negative value at a non-field size is not a witness."
  },
  {
    "idea": "Search graphic 2-sums of cliques, especially two cliques of very unequal sizes.",
    "why": "Deleting the shared edge leaves two nonadjacent hubs and ab induced four-cycles across the separator. Despite growing rank, all contractions fit in at most 3(a+1)(b+1) states.",
    "compute": "Start from K_{a+2} and K_{b+2} sharing one edge, then delete it, a,b≥2. Record remaining clique sizes and hub state N (nonadjacent), E (adjacent), or U (merged). For target sizes i,j put W_k(a,i)=Σ_{h=0}^i(−1)^(i−h)binom(i,h)(k+h)^a/i! and P_k=W_k(a,i)W_k(b,j), using 0⁰=1. Multiplicities to (N,E,U) are (P₀,P₂−P₀,P₁−P₀) from N, (0,P₂,P₁) from E, and (0,0,P₁) from U. Compute H_s=(−x)^(v_s−1)−Σ n_st(−1)^d[d+1]H_t for vertex drop d=v_s−v_t>0, starting at one vertex.",
    "progress_signal": "For a specified a,b report H and the Sturm variation drop at both infinities for H/gcd(H,H′). A drop below its degree certifies a nonreal pair without mistaking a repeated real root for failure."
  },
  {
    "idea": "Search cycle matroids of K_{a,b,1^c}, increasing one independent side at fixed a,c.",
    "why": "This gives a second inexpensive growing-rank graphic search: contracting a connected nonsingleton block makes it universal. At fixed a,c only O(b) quotient states are reachable.",
    "compute": "Use a,b≥2,c≥1. For a contraction retaining i,j singleton vertices from the two independent sides and k universal blocks, the multiplicity is a!b!c!/(i!j!k!) times [u^(a−i)v^(b−j)w^c](exp(u+v+w)−exp(u)−exp(v)+1)^k. Coefficient extraction needs only finite exact series. The quotient is K_{i,j,1^k}; use the vertex-drop recurrence of the preceding graphic search.",
    "progress_signal": "An explicit triple and a deficient square-free Sturm count certify failure. Vary the side imbalance rather than testing only balanced multipartite graphs."
  },
  {
    "idea": "Use pure projective geometries as a high-rank control, prioritizing q=2 rather than large q.",
    "why": "At fixed r, q^(−binom(r,2))Γ(qz) tends to Σ_j binom(r−1−j,j)z^j, a path matching polynomial with simple negative zeros. Thus sufficiently large q at fixed rank supports the conjecture rather than supplying a promising collision.",
    "compute": "Set H₀=1 and H_r=Σ_{d=1}^r Gaussian(r,d;q)H_{r−d}∏_{i=1}^{d−1}(q^i x−1). The product is exactly the sign-twisted reversed characteristic kernel divided by x−1 on a dimension-d interval. This uses one polynomial per rank and no flat enumeration.",
    "progress_signal": "Increase r at small prime powers and apply an exact square-free Sturm count to Γ. To close a fixed rank for all q, isolate its gamma-discriminant zeros, test complementary intervals, and test admissible boundary values separately."
  }
]
