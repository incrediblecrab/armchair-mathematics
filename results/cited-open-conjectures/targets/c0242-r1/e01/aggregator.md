[
  {
    "idea": "Use one five-point search for two families: on n=2m, select weights m,m±a,m±b with a odd; on n=2m+1, start at F(0)=0 and flip at those five jump indices with a even. In both cases b is even, 0<a<b≤m, and n>8192.",
    "why": "Five weights are the minimum support for four vanishing moments, by Vandermonde. The jump profile has the same deficit as F because taking a forward difference lowers both grid size and degree by one. Both families therefore share an exact test with only O(√m) inner radii per size.",
    "compute": "Set R_0=1 and R_j=R_(j−1)(m−j+1)/(m+j). Scan a only while R_a>1/2. Both moment equations force b²=2a²R_a/(2R_a−1). Require this rational to be the square of an admissible even integer, then test b²R_b=a²R_a by cross-multiplication.",
    "progress_signal": "Report the branch and (m,a,b). The square test and final equality make centered alternating binomial moments 0 through 3 vanish; the normalized fourth is a²b². The first nonzero moment gives the deficit because the nth finite difference annihilates degrees below n but not degree n. Thus a hit has deficit exactly 4. No passing parameter is supplied."
  },
  {
    "idea": "Search odd n>8192 with F(k)=1 exactly when |n−2k| is a, b=a+2, or c, where a is odd and c>b is congruent to a modulo 4.",
    "why": "The adjacent inner radii eliminate n algebraically. For each a, a finite divisor list covers every possible outer radius and dimension.",
    "compute": "Set K=ab(a+b)²/2. For each positive divisor D of K, require c²=D+a²+ab+b² to give an admissible c. Put n=ab+K/D and require n odd and n≥c. With A_j=j·binom(n,(n−j)/2), test (c²−b²)A_c=(b²−a²)A_a using adjacent binomial ratios.",
    "progress_signal": "Report (a,b,c,n) and verify A_a−A_b+A_c=a²A_a−b²A_b+c²A_c=0. Reflection kills the even moments. The degree-five test x(x²−a²)(x²−b²), with x=n−2k, leaves only the noncanceling pair at ±c, certifying deficit exactly 5."
  },
  {
    "idea": "Search two reflected adjacent-layer packets on n=N−1>8192 for even N. Select {r−1,r} and its reflection for r=p,q, where 1≤q<p<N/2 are odd.",
    "why": "A factor-pair sieve replaces a search over two freely chosen packets. Most pairs can be rejected by integer square tests before computing a binomial ratio.",
    "compute": "Enumerate positive d,e with de=2N(N−1). Require N−d=u² and N+e=v² for positive integers u,v yielding admissible p=(N−u)/2 and q=(N−v)/2. Test d·∏_{s=q+1}^p(N−s+1)=e·∏_{s=q+1}^p s.",
    "progress_signal": "Report (N,p,q,d,e) and the equal integer products. The equality is d·binom(N,p)=e·binom(N,q); together with de=2N(N−1) it cancels moments 1 and 3. Reflection cancels 0, 2, and 4, certifying deficit at least 5."
  },
  {
    "idea": "Search three adjacent-layer packets on even n=2m>8192: select distances a,a+1,b,b+1,c,c+1 from m, with 1≤a<b<c<m and both gaps odd and at least 3.",
    "why": "Each offset triple has at most one candidate dimension. The comparisons use products over the gaps, so narrow packets far from the center are inexpensive to test.",
    "compute": "Put h_s=s(s+1), w_s=binom(2m,m−s)−binom(2m,m−s−1), and R(i,j)=w_j/w_i=((2j+1)/(2i+1))·∏_{s=i}^{j−1}(m−s)/(m+s+2). By doubling and integer bisection, find the first admissible m with R(b,c)≥(h_b−h_a)/(h_c−h_a). This ratio increases strictly. Require equality, then test R(a,b)=(h_c−h_a)/(h_c−h_b).",
    "progress_signal": "Report (m,a,b,c) and both exact ratios. They give w_a+w_c=w_b and w_a h_a+w_c h_c=w_b h_b. After those cancellations, the fourth moment is a nonzero factor times w_a(h_a−h_b)²+w_c(h_c−h_b)², certifying deficit exactly 4."
  },
  {
    "idea": "Search four reflected residue pairs of odd period L. Take p>8192 prime with p≡1 mod 30, n=p+3=2h, and 4n≤L²≤16n. Select k−h≡±a mod L for four distinct a in [1,(L−1)/2].",
    "why": "Two cyclic coefficient rows test all four-offset profiles at a given (n,L). Opposite pair sums reduce the offset search from quartic to quadratic in L.",
    "compute": "Let c_s(a)=[z^a](z+z⁻¹−2)^s modulo z^L−1, and form V_a=(c_h(a),c_(h−1)(a)). Hash pair sums and match negatives from disjoint pairs. Modular arithmetic suffices for rejection; recompute matches over the integers.",
    "progress_signal": "Report (p,L,A) with the two integer sums Σ_{a∈A}V_a=(0,0). Their doubles are the centered differences of orders n and n−2. Reflection makes the interpolant even about h, so these zeros certify deficit at least 4; a nonzero order-(n−4) difference certifies exactly 4."
  },
  {
    "idea": "Use a consecutive-root search for three or four mirrored packets on n=2H−1>8192. For each offset s in S select H−1−s,H−s,H−1+s,H+s.",
    "why": "One polynomial handles both packet counts. Its degree depends on the span of S, not on n, so tightly clustered offsets can be tested across all dimensions at once.",
    "compute": "Write a=min S, c=max S. Form P(X)=Σ_{s∈S}(−1)^s(X−2s²)∏_{j=a}^{s−1}(X−j)∏_{j=s}^{c−1}(X+j+1). Find integer roots H of gcd(P(X),P(X−1)). For three packets require a≥1, gaps≥2 and H≥c+2; for four require a≥2, gaps≥3 and H≥c+4.",
    "progress_signal": "Report S,H and P(H)=P(H−1)=0. These are first-moment zeros on the original and centrally restricted grids. The first lowers the degree enough that restriction preserves it; the second then gives degree at most n−5."
  },
  {
    "idea": "Search nine-transition profiles on n=2m+1>8192: start at zero and flip at m and m±a,m±b,m±c,m±d, with 1≤a<b<c<d≤m.",
    "why": "Four cutoffs give more freedom than the five-transition search. At fixed m the two exact moment conditions form one ordered pair-sum lookup, avoiding enumeration of all quadruples.",
    "compute": "Set C=binom(2m,m) and V_s=(−1)^s binom(2m,m−s)(1,s²). Seek (V_a−V_b)+(V_c−V_d)=(C/2,0). Sweep c upward, hashing earlier differences with b<c and querying for each d>c. This takes O(m²) pair operations per dimension; modular matches require integer verification.",
    "progress_signal": "Report (m,a,b,c,d) and both coordinates of the exact vector equality. They cancel moments 0 and 2 of the jump profile; reflection cancels 1 and 3. Its deficit, and hence that of F, is at least 4."
  },
  {
    "idea": "Search parity-balanced residue profiles on n=30t+4=2h, t≥273. For period 2m with 10≤m≤h/2, select k−h≡±a mod 2m for three even and three odd distances in [1,m−1].",
    "why": "Balancing parities cancels the parity Fourier mode before searching. This tests a different periodic family from the odd-period search, but needs cubic rather than quadratic lookup, favoring small periods first.",
    "compute": "Set B_s(a)=[z^a](2+z+z⁻¹)^s modulo z^(2m)−1 and V_a=(B_h(a),B_(h−1)(a)). Hash sums of three distinct even-offset vectors and query sums of three distinct odd-offset vectors. Screen modulo a machine prime, then verify surviving collisions over the integers.",
    "progress_signal": "Report (t,m,E,O) and the equal integer sums Σ_{a∈E}V_a=Σ_{a∈O}V_a. Their coordinate differences are, up to nonzero signed factors, the centered differences of orders n and n−2. Reflection then certifies deficit at least 4."
  }
]
