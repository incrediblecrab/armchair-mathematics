[
  {
    "idea": "Test the two congruence-simplex families with one residue filter. Take the nonnegative slice Σwᵢxᵢ=D subject to Σℓᵢxᵢ=0 mod g, with three blocks of positive sizes (a,b,c). Use either (D,g;w;ℓ)=(6,3;(1,1,1);(0,1,2)), with 6 dividing a+b+c and b≡c mod 3, or (4,2;(1,1,2);(1,0,1)), with 4 dividing a+b+2c and a≡c mod 2.",
    "why": "These have the cheapest high-degree sign test: its arithmetic rank is independent of dimension. The all-ones vector gives a reflexive translate at index r=Σwᵢ/D. Both one-coordinate-per-block seed triangles have regular unimodular flag triangulations: cone from the interior point over the subdivided boundary, bisecting the three center-to-corner edges as well for the mod-3 seed. Splitting coordinates within a block is an integral chimney and preserves the triangulation hypotheses.",
    "compute": "In Z[t,z,u]/(zᴰ−t,uᵍ−1), take the z⁰u⁰ coefficient of ∏ᵢ Σ_{j=0}^{D/wᵢ−1} z^(wᵢj)u^(ℓᵢj). This is H=h* by digit decomposition; s=deg H=a+b+c−r. For even s, specialize t=−1 before powering the three distinct factors: γ_(s/2)=(−1)^(s/2)H(−1). Throughout this list, the full exact test from counts is hⱼ=Σ_{k=0}^j(−1)^(j−k) binom(d+1,j−k)L(k), then γⱼ=hⱼ−Σ_{i<j}binom(s−2i,j−i)γᵢ, starting at i=0 and stopping at j=floor(s/2).",
    "progress_signal": "Sweep admissible block multiplicities using ranks 18 and 8 respectively. A negative signed evaluation alone certifies a counterexample; a nonnegative one settles only the top coefficient. The mod-3 case (2,2,2) gives γ=(1,145,700), not a counterexample."
  },
  {
    "idea": "Merge the directed theta graphs, graded path cones and one-height simplex fibers into a single two-terminal path search. Pin x_A=0. Choose index R≥1, integer M, and internally disjoint paths in both directions. For a path of length ℓ and direction ε=+1 from A to B or −1 on return, require C=(ℓ+εM)/R integral. Impose x_v−x_u≤c_e on its arcs, with c_e=C on its first arc and zero elsewhere.",
    "why": "This retains the unequal lengths, asymmetric multiplicities and variable indices without searching equivalent presentations. Set m_A=0 and advance m by Rc_e−1 on each arc; all paths agree on m_B=M. Thus RP−m has unit facet offsets and integral polar. The integer difference bounds give the regular unimodular flag alcove triangulation. Summing positive integer slacks around a directed cycle rules out interior points below index R.",
    "compute": "At x_B=z in kP, a path contributes binom(kC−εz+ℓ−1,ℓ−1) if kC−εz≥0, zero otherwise. Sum the product over feasible integer z, using powers for repeated paths. Use d=1+Σ_paths(ℓ−1) and s=d+1−R. For fixed shortest-path capacities, all signs take O(s²) height summands. R=1,M=0 recovers the directed reflexive bases; R=2,M=0 with lengths 2 and 4 recovers the index-two simplex fibers.",
    "progress_signal": "Vary direction imbalance and index before increasing multiplicities along a single ray. At R=3,M=−1, one forward path of each length 1,4 and one return path of each length 2,5 give γ=(1,153,1584,1773). Record the path multiset, R, M and the first negative coefficient if found."
  },
  {
    "idea": "Test cyclic Cayley polytopes at their top coefficient. For r≥3, m≥4 and p=2m, take zᵢ≥0 with Σzᵢ=1 and cyclic nonnegative p-coordinate blocks yᵢ with Σₕyᵢₕ≤mzᵢ+(m+1)zᵢ₊₁.",
    "why": "This tests cyclic coupling rather than another one-height slice, yet large cycle lengths require only matrix powering. At dilation r the all-ones point has every facet slack one, and smaller dilates cannot have all zᵢ positive. Adjoining the block prefix sums in reverse order gives integral chimneys over the color simplex, hence a regular unimodular flag triangulation.",
    "compute": "Put cᵢ(b)=[Xⁱ]binom(mX+(m+1)b+p,p). For 0≤i,j≤p set e=p−i+j and Nᵢⱼ(t)=(1−t)^(e+1)Σ_{b≥0}bʲcᵢ(b)tᵇ; its coefficients through degree e determine it exactly. Expanding the cyclic product of block counts gives H(t)=tr(N(t)^r): the denominator shifts j−i cancel in each trace term. Here s=2mr, so test (−1)^(mr)tr(N(−1)^r) first.",
    "progress_signal": "For fixed m, build one exact (2m+1)-square matrix and scan r without enumerating height compositions. A negative signed trace certifies (r,m,γ_mr); otherwise the polynomial matrix gives the lower coefficients too."
  },
  {
    "idea": "Search central hypersimplices and their shared-coordinate extensions together. For m≥2 and r≥1, use r blocks of 2m−1 coordinates in [0,1], each summing to m−z for the same z∈[0,1].",
    "why": "The ordinary central hypersimplex is exactly r=1, not a separate search. Doubling and subtracting the all-ones point leaves unit coordinate bounds, proving index two. Block prefix sums with a common endpoint give the quadratic alcove triangulation. The coupled cases remain inexpensive and the ordinary m=2 case already has a zero top coefficient.",
    "compute": "Let B(k,u)=[vᵘ](1+v+⋯+vᵏ)^(2m−1). Then L(k)=Σ_{j=0}^k B(k,mk−j)^r. Compute B by binomial inclusion–exclusion or polynomial multiplication. Use d=1+r(2m−2), s=d−1, and counts only through k=r(m−1).",
    "progress_signal": "Compare the top and near-top signs as r leaves 1, testing the undilated object rather than its reflexive double. At (m,r)=(2,2), L(0..2)=(1,18,121) gives γ=(1,8,6)."
  },
  {
    "idea": "Search reflexive two-terminal bases with at least one bidirected path. Use internally disjoint paths of lengths 2 or 3, each forward, backward or bidirected, and impose the unit potential-difference bound on every arc with one terminal pinned.",
    "why": "Bidirected paths contribute bounded increments rather than the unrestricted slack compositions of the directed search. The bases are reflexive and alcove-triangulated. Unit pyramids preserve h*, and free sums with [−1,1] preserve γ, so neither should be scanned separately. Even doubling the unit pyramid cannot create the first negative sign: for base dimension d, each base γᵢ contributes the even part of xⁱ(1+x²+2x)^(d+1−i), a nonnegative γ-combination in t=x².",
    "compute": "At terminal difference z, a directed path contributes binom(ℓk−εz+ℓ−1,ℓ−1) for nonnegative slack. A bidirected path contributes [v^(ℓk+z)](1+v+⋯+v^(2k))^ℓ. Sum their product over feasible z and use s=d=1+Σ_paths(ℓ−1). With these bounded lengths the complete test costs O(d²) height summands for fixed path types.",
    "progress_signal": "Compare mixed directions with the fully bidirected base, not with repeated pyramids or suspensions of the same base. One forward length-2, one return length-3 and one bidirected length-2 path give L(1)=234, L(2)=3000 and γ=(1,223,932)."
  },
  {
    "idea": "Vary the coupling at fixed dimension in the two-part Cayley family. For p,q≥2 and 1≤c<q, take 0≤z≤1, x∈R^p and y∈R^q nonnegative, with Σx≤1+(p−1)z and Σy≤1+(q−c−1)z+cx₁.",
    "why": "Unlike changing a path multiplicity, changing c preserves both dimension and γ-degree, so sign comparisons isolate the coupling. The all-ones point in the double has unit slacks; no interior integer height exists in the original. Adjoining z, then the x and y coordinates in order, gives integral chimneys and a quadratic triangulation.",
    "compute": "For each j=0,…,k put A=k+(p−1)j and B=k+(q−c−1)j. Sum binom(A−l+p−1,p−1)binom(B+cl+q,q) over 0≤l≤A and all j to obtain L(k). Use d=p+q+1 and s=p+q. For fixed p,q each γᵢ is a polynomial in c of degree at most q; the inner summation bounds do not depend on c.",
    "progress_signal": "Scan all admissible integer c at each (p,q) before raising dimension. The smallest case (2,2,1) gives L(0..2)=(1,43,343) and γ=(1,33,28)."
  },
  {
    "idea": "Add a second independent terminal height using the directed triangle. Pin z₀=0. On each cyclic side i take n chains with r−1 private coordinates weakly increasing from zᵢ to zᵢ₊₁+1, and n chains with 2r−1 private coordinates from zᵢ₊₁ to zᵢ+2, for r≥2, n≥1.",
    "why": "The cycle imposes a global sum on three spans, unlike independent paths conditioned on one terminal. The difference bounds give a quadratic triangulation. In rP, zero terminal heights and private heights 1,2,… give unit slacks; the three forward spans sum to 3k in kP, forcing k≥r at any interior lattice point.",
    "compute": "Set Wₖ(a)=binom(a+r−1,r−1)binom(3k−a+2r−1,2r−1). Then L(k)=[x^(3k)](Σ_{a=0}^{3k}Wₖ(a)^n xᵃ)^3. Use d=2+3n(3r−2) and s=d+1−r. This is a truncated polynomial convolution, with multiplicity appearing only as an exponent.",
    "progress_signal": "Scan small r at increasing n, including indices near floor(s/2). At fixed r and coefficient index, grouping equal exponential bases in n also permits an exact eventual-sign test."
  },
  {
    "idea": "Merge the two planar cubic bipartite matching-face searches. Start with n concentric hexagons: join layers i,i+1 at positions of parity i, and cap the even positions of layer 1 and parity-n positions of layer n. Then try four rows over 2n cyclic columns, n≥2, with vertical neighbors joined and horizontal edges in rows 1,4 always, row 2 on even cuts and row 3 on odd cuts.",
    "why": "For either graph, use the perfect-matching polytope. Subtracting the all-ones edge vector in its triple gives unit nonnegativity offsets, while three positive integer incident weights require margin at least three. After subtracting a matching, integral circulations are integral planar face-height differences, giving a quadratic alcove triangulation. The hexagonal transfer is cheaper; the four-row tube tests cyclic rather than capped closure.",
    "compute": "At margin k, form the one-layer matrix T from incoming to outgoing cut weights. Its entry counts nonnegative internal edge weights: propagate each next edge as k minus the incident cut weights and previous edge. For a hexagon, try initial edge values 0,…,k and require closure; the cut states are triples summing to k. For a four-row column, start and end at zero; cut states have three active entries in 0,…,k. Alternating layers use T transposed. Thus L_hex(k)=1ᵀ(TTᵀ)^floor(n/2) T^(n mod 2)1 and L_four(k)=tr((TTᵀ)^n). Use d=3n+2 and 4n+1 respectively, with s=d−2.",
    "progress_signal": "Skip γ₁ in the hexagonal scan: it is 3^(n+1)−6n−3≥0. For the four-row scan, n=2 gives L(1)=41 and γ₁=24. A higher negative entry must be reported with the graph type and n."
  },
  {
    "idea": "Test mixed Cartesian powers S_n×(S_m)^q, where S_l has nonnegative coordinates and every consecutive triple sums to at most one, with n,m≥7 and q≥1.",
    "why": "Prefix sums give integer difference bounds on the whole product. Its quadruple translated by the all-ones point has unit slacks, and three positive coordinates require margin at least four for strict feasibility. The index and triangulation are therefore certified, but varying q costs more at growing coefficient indices than the preceding scalar slice tests.",
    "compute": "Index Tₖ by pairs (a,b)≥0 with a+b≤k. Allow transitions (a,b)→(b,c) exactly when a+b+c≤k. Cache F_l(k)=1ᵀTₖ^(l−2)1 and use L(k)=F_n(k)F_m(k)^q, d=n+qm, s=d−3.",
    "progress_signal": "Probe growing indices as q increases. At fixed i≥1 the term F_n(i)F_m(i)^q eventually dominates the lower-k terms in γᵢ because their exponential bases are strictly smaller. Failure of magic positivity is not a negative γ certificate."
  },
  {
    "idea": "Test products A_p×A_q of cyclic increment polytopes, starting with q=2. For even p≥8 and even q≥2, define A_l by pinned cyclic potentials with |xᵢ₊₁−xᵢ|≤1 and xᵢ₊₂−xᵢ≤1.",
    "why": "Unit difference bounds certify reflexivity and the quadratic alcove triangulation. This is ranked last because closing the cycle requires tracking a Laurent exponent as well as a transfer state. The interval factor A₂ gives a cheaper first test with a direct interpretation of the top sign.",
    "compute": "For a,b∈{−k,…,k}, set Tₖ(z)ₐᵦ=zᵇ if a+b≤k and zero otherwise. Then F_l(k)=[z⁰]tr(Tₖ(z)^l) counts closed increment sequences of total zero. Use L(k)=F_p(k)F_q(k) and s=d=p+q−2. Exact powering modulo z^(2k max(p,q)+1)−1 cannot alias a nonzero exponent to zero.",
    "progress_signal": "For q=2 use F₂(k)=2k+1: the product's top coefficient is exactly 4γ_(p/2−1)(A_p). Test that factor coefficient directly before paying for a second nontrivial cyclic transfer."
  }
]
