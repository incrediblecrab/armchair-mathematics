[
  {
    "idea": "Start with four reflected residue pairs at n=8194. Set h=4097 and F(k)=1 exactly when k−h is congruent modulo 91 to ±a for one of four distinct radii a in {3,…,45}.",
    "why": "This gives a concrete first search: only 903 pair sums are needed. Both required cancellations already hold modulo 8191 for every choice of radii, but no choice is known here to work over the integers.",
    "compute": "More generally take odd m≥13, t≥1, p=30tm+1 prime, n=p+3>8192 and h=n/2. In Z[x]/(x^m−1), let c_r(a) be the coefficient at residue a of (x+x⁻¹−2)^r. Compute v_a=(c_h(a),c_{h−1}(a)) for 3≤a≤(m−1)/2. Hash v_a+v_b and look for its negative from a disjoint pair. The starting parameters are (m,t,p)=(91,3,8191).",
    "progress_signal": "Four explicit radii with integer vector sum (0,0) certify δ=4. Their sum gives half of each of the top two even centered differences; reflection removes the odd degrees. The next centered difference is nonzero: modulo p it equals 240t, since (1−x)^(p−1) has every coefficient equal to 1 modulo p."
  },
  {
    "idea": "Use one two-radius search for both five occupied layers and five jumps. Take even b and 0<a<b≤m. For odd a use n=2m and support |k−m| in {0,a,b}; for even a use n=2m+1, start at F(0)=0, and toggle from k to k+1 at k=m−b,m−a,m,m+a,m+b. Require n>8192.",
    "why": "Five occupied layers are the minimum compatible with deficit four by root counting. The five-jump profile supplies the other parity of a at the same search cost: its first difference has the same deficit as F and gives the same two equations.",
    "compute": "Put R_j=∏_{i=0}^{j−1}(m−i)/(m+i+1). Keep only b²>2a² and b<3a². For each pair, R_a strictly increases to 1, so use doubling and integer bisection to find the first admissible m with 2(b²−a²)R_a≥b². Reject a strict overshoot; at equality test b²R_b=a²R_a by cross-multiplication. The finite b bound follows from R_a≥1−a²/(m+1): if b≥2a, its required value is at most 2/3.",
    "progress_signal": "A passing (a,b,m) gives normalized alternating centered moments (0,0,0,0,a²b²) for the layer indicator or the first difference, proving δ(F)=4. A failed pair is excluded in every admissible dimension, not just up to a cutoff."
  },
  {
    "idea": "Combine three reflected pairs on odd n with three reflected pairs of adjacent layers on even n. Choose 0≤a<b<c≤m with odd gaps. On n=2m+1 select |n−2k| in {2a+1,2b+1,2c+1}. On n=2m select |k−m| in {a,a+1,b,b+1,c,c+1} when a≥1, c<m and both gaps are at least 3. Require n>8192.",
    "why": "These constructions need only one search: E_u=binom(2m,m−u)−binom(2m,m−u−1) is also (2u+1)binom(2m+1,m−u)/(2m+1). Start with b=a+1 on the odd grid, where a divisor enumeration replaces the search over both c and m.",
    "compute": "Put x_u=u(u+1) and L=(x_b−x_a)/(x_c−x_b). Test E_c/E_a=L and E_b/E_a=1+L. For b=a+1, set s=2a+2 and M=2s²(s²−1); enumerate positive d dividing M with (2c+1)²=3s²+1+d and 2m+1=s²−1+M/d. For general triples use E_v/E_u=((2v+1)/(2u+1))∏_{j=u}^{v−1}(m−j)/(m+j+2). Reject L≥(2c+1)/(2a+1); otherwise monotone integer bisection after doubling isolates the only possible m for the first equality. Verify both by integer products.",
    "progress_signal": "Both equalities make the signed E-weighted sums of 1 and x vanish. The signed sum of x² is then E_a(x_b−x_a)(x_c−x_a)>0, certifying deficit exactly 5 on the odd grid and exactly 4 on the eligible even grid."
  },
  {
    "idea": "Match three even residue pairs against three odd residue pairs. Take n=30s+4, s≥273, h=n/2 and 8≤m≤h/2. Choose even and odd triples A and B in {1,…,m−1}; select k when k−h modulo 2m belongs to ±(A∪B).",
    "why": "At each size and period, reflection leaves two degrees to eliminate. Separating the parities turns six-radius enumeration into O(m³) triple sums, and the equal triple sizes cancel the common constant contribution to each residue sum.",
    "compute": "Let C_r(j) be the coefficient at residue j of (z⁻¹+2+z)^r modulo z^(2m)−1. Compute the vectors (C_h(j),C_{h−1}(j)) by repeated squaring and one final multiplication. Hash sums for even triples and look up sums for odd triples. A modular screen is sufficient for rejection only.",
    "progress_signal": "An explicit A,B with equal vector sums over Z certifies δ(F)≥4: twice the difference of the sums in coordinate r, times (−1)^r, is the centered forward difference of order 2r for r=h,h−1. Both vanish, and the interpolant is even about h."
  },
  {
    "idea": "Test 16-layer finite-difference stencils by polynomial gcd, starting with small odd b≥5. For h≥1 put R={0,1,3,4,b,b+1,b+3,b+4}; select k on n=2m when |k−m|=h+r for r in R.",
    "why": "One gcd tests every dimension for fixed (b,h). Its polynomial degree is at most b+4, independent of h and m, so short stencils are the cheapest cases.",
    "compute": "Put L=b+4 and P(X)=Σ_{r∈R}(−1)^r [∏_{i=0}^{r−1}(X−h−i)] [∏_{i=r+1}^{L}(X+h+i)]. Compute gcd(P(X),P(X−1)) over Q and extract integer roots m≥max(4097,h+L).",
    "progress_signal": "A qualifying root gives P(m)=P(m−1)=0. These are the numerators of the centered differences of orders 2m and 2m−2 after removing nonzero binomial factors. Reflection then certifies δ(F)≥4; a gcd with no qualifying integer root excludes that stencil at all admissible sizes."
  },
  {
    "idea": "Search five reflected radius pairs with signs +,−,−,+,+. On n=2m>8192 select |k−m| in {a,b,c,d,e}, where 1≤a<b<c<d<e≤m, a,d,e are even and b,c are odd.",
    "why": "The five radii give more freedom to satisfy two moment equations, but the number of tuples makes this costlier. A monotone combination still reduces each tuple to at most one dimension.",
    "compute": "Write B_j=binom(2m,m−j), A=Σ ε_j B_j and T=Σ ε_j j²B_j with the stated signs. Set H=(T−a²A)/B_c. The positive terms involving B_d/B_c and B_e/B_c increase with m, while B_b/B_c decreases and has a negative coefficient. Thus H increases to d²+e²−b²−c²>0. From max(4097,e), double and bisect to find the first m with H≥0, using exact binomial-ratio products; test H=0 and A=0 there.",
    "progress_signal": "An explicit tuple and m with H=A=0 give T=0 as well. A and T are the zeroth and second alternating centered moments up to a common nonzero factor; reflection kills the first and third, certifying δ(F)≥4."
  }
]
