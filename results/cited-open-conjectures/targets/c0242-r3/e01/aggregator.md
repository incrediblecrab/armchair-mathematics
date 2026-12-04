[
  {
    "idea": "Search the five-layer profile and its signed-jump variant together. For n=2m, occupy m, m±a, m±b with a odd and b even. For n=2m+1, take a,b both even and start F at 0 with successive jumps +1,−1,+1,−1,+1 at m−b,m−a,m,m+a,m+b.",
    "why": "One bounded search covers both constructions. Taking a forward difference preserves deficit when the grid length and polynomial degree each drop by one. In either branch, reflection cancels the odd moments, and the same two binomial ratios decide the result.",
    "compute": "Take 0<a<b≤m, n>8192, b²>2a². Write R(i,j)=∏_{h=i}^{j−1}(m−h)/(m+h+1). Bisect for R(a,b)=a²/b² on b≤m≤b²−a−1, using integer cross-products. The ratio strictly increases, and the upper bound follows from 1−R(a,b)≤(b²−a²)/(m+a+1). At the sole possible equality, test 2(b²−a²)R(0,a)=b².",
    "progress_signal": "Both equalities give deficit exactly 4: after division by the signed central binomial coefficient, moments 0 through 3 vanish and moment 4 is a²b². A strict bisection overshoot eliminates both constructions for that radius pair. No simultaneous hit is supplied."
  },
  {
    "idea": "Search three reflected adjacent-layer pairs in even dimension. Set n=2m>8192 and occupy exactly the radii |k−m| in {a,a+1,b,b+1,c,c+1}, where 1≤a<b<c<m and both gaps are odd and at least 3.",
    "why": "The edge-orbit, Lucas-mask, and layer-selector proposals give the same twelve weights. Only the two gap lengths control the product cost, and fixing them leaves finitely many middle radii to test.",
    "compute": "Put t_r=r(r+1) and R(i,j)=[(2j+1)/(2i+1)]∏_{h=i}^{j−1}(m−h)/(m+h+2). Require R(a,b)=(t_c−t_a)/(t_c−t_b) and R(b,c)=(t_b−t_a)/(t_c−t_a). Discard 2b+1≥3(c−a), or a first target at least (2b+1)/(2a+1). Otherwise bracket and bisect the strictly increasing first ratio, then test the second by cross-multiplication.",
    "progress_signal": "Both equalities certify deficit exactly 4. With D_b=binom(2m,m+b)−binom(2m,m+b+1), the absolute fourth centered moment is 2D_b(t_b−t_a)(t_c−t_b)>0. A miss excludes every admissible dimension for that triple."
  },
  {
    "idea": "Perturb an exact deficit-three seed in odd dimension. Take N=4t², n=N−1, t≥48 divisible by 3, and a=N/2−t. For r=a−p,a,a+q occupy r−1,r,N−r−1,N−r, with odd p,q≥3, a−p≥1 and q<t.",
    "why": "The middle group alone is a verified near miss: its second Krawtchouk test vanishes but its fourth does not. The added groups have opposite second-test signs. Short gaps are cheap because one polynomial gcd tests all t for fixed p,q.",
    "compute": "Set x_r=N−2r, K₂(r)=(x_r²−N)/2 and K₄(r)=[x_r⁴−(6N−8)x_r²+3N(N−2)]/24. For j=2,4 form D_j=K_j(a)−L K_j(a−p)−R K_j(a+q), where L and R are binom(N,a−p)/binom(N,a) and binom(N,a+q)/binom(N,a), expanded as products of p and q factors. Clear denominators and find admissible integer roots of the two numerators' gcd in t.",
    "progress_signal": "An admissible common root gives two exact zeros; reflection kills the other two required levels. In fact the deficit would be at least 5, since the reflected interpolant has even degree and n is odd. The unperturbed seed is not a counterexample."
  },
  {
    "idea": "Search reflection-symmetric periodic profiles by matching triples. Set n=30t+4, t≥273, h=n/2, and choose an even period 16≤M≤h. Accept offsets k−h congruent to ±r modulo M for three distinct even radii E and three distinct odd radii O, all in 1≤r<M/2.",
    "why": "A table of triple sums tests all six-radius choices in O(M³) vector additions per dimension and period. This offers many more candidates than a sparse-radius scan at modest periods.",
    "compute": "Let L=n−3 and compute b_i=[z^i]((1+z)^L mod (z^M−1)) by binary powering. With indices modulo M, form v(r)=(b_{h+r}+b_{h−r}, b_{h+r−1}+b_{h−r−1}). Hash even-triple sums and look up odd-triple sums. Modular arithmetic can screen candidates; recompute collisions over the integers.",
    "progress_signal": "An integer equality Σ_E v(r)=Σ_O v(r), reported with (t,M,E,O), makes the Lth forward difference zero at 0 and 1, and by reflection at 2 and 3. That difference has degree at most 3, so these four roots certify deg(q_F)≤n−4. A modular collision alone does not."
  },
  {
    "idea": "Search five noncentral reflected radii in n=2m>8192. Occupy |k−m| in {d₀,d₁,d₂,d₃,d₄}, with 0<d₀<⋯<d₄≤m and parity signs (+,−,−,+,+) up to a common sign.",
    "why": "The extra radii allow more cancellations, but enumerating five radii costs more than the earlier searches. Eliminating the innermost binomial weight still leaves at most one dimension per tuple.",
    "compute": "Put B_i=binom(2m,m−d_i) and w_i=d_i²−d₀². Bracket and bisect for (w₃B₃+w₄B₄)/(w₁B₁+w₂B₂)=1 using exact binomial ratios. This ratio strictly increases because each numerator radius exceeds each denominator radius, and its limit exceeds 1. At an exact equality test B₀−B₁−B₂+B₃+B₄=0.",
    "progress_signal": "Both equalities certify deficit exactly 4. To see the fourth moment survives, choose a monic quadratic in d² with one root between d₀² and d₁² and the other between d₂² and d₃². Its signs match the five prescribed signs, so its signed binomial sum is positive; the constant and quadratic-in-d moments have already vanished."
  },
  {
    "idea": "Use one reflected-support gcd search for the binary fingerprints, dyadic affine flats, and weighted fingerprints. Write n=2m+e>8192, e∈{0,1}, and occupy m−a−i and its reflection for i∈S, with a≥1 and a+max(S)≤m.",
    "why": "Rank these templates by support width: try small ordinary binary kernels and dyadic flats before the wider weighted fingerprints. Their mod-2 or unweighted cancellations are useful filters, not real-degree certificates.",
    "compute": "For a binary kernel use S={int(b):Hb=0} with two binary checks. For an aligned affine 3-flat u+A in a lower s-bit block, use S={max(A)−d:d∈A}, require u=m−a−max(A) to be a nonnegative multiple of 2^s, and keep e=0, n≡−2 mod 2^s. For the weighted branch use e=0 and S={Σ_j(2^(j+1)−1)b_j:Hb=0}, with rank-two H whose row-space words each have at least four zero coordinates. Put w=max(S), B_i(X)=∏_{h=0}^{i−1}(X−a−h)∏_{h=i}^{w−1}(X+a+e+1+h), and P_j(X)=Σ_{i∈S}(−1)^i(2a+2i+e)^j B_i(X). Find admissible integer roots of gcd(P_e,P_{e+2}) over the rationals.",
    "progress_signal": "An admissible root m gives the two required binomial-moment zeros exactly; reflection gives the other two. No integer root excludes every dimension for that fixed template, offset and parity. The supplied n=9215 example has a nonzero third moment and therefore does not pass."
  }
]
