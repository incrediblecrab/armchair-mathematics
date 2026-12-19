[
  {
    "idea": "Flip 03 to 26 and test the 26-direction first. In T=(26,36,06,02,35,68), use H=15·17^(2k)·18³·24·25²·57^(3l), with k,l independently in {1,2,4}.",
    "why": "The smallest product has degree 12, and there is a nonsplitting configuration for this specific direction: the segments {02,26}, {26,06}, {06,02} together with two {68} singletons admit the doubled height step but no zero signing. This is stronger targeting evidence than a negative mixed minor.",
    "compute": "Write the old seed as (a,b,c,x,y,z)=(03,36,06,02,35,68). Since a·26=bx+c, the complete layer at 26-exponent −r is K_r=(bx+c)^r[a^r]H. Use exact Laurent division for r<0. For every five-vector w supported in both K_(r−1) and K_(r+1), extract A_j=[w]K_j, taking an absent midpoint as zero.",
    "progress_signal": "A_r²<A_(r−1)A_(r+1) gives center (−r,w) and ordered triple (A_(r+1),A_r,A_(r−1)). Otherwise the scan excludes every 26-center for the tested powers, not just the center suggested by the nonsplitting configuration."
  },
  {
    "idea": "Add 57 to the 07-ear lift and merge the finite-power and unbounded-power tests. In (a,b,c,d,e,f)=(04,13,14,46,06,07), take F=27^r·28^v·35^m·57^k. Start with (r,v,m)=(1,2,24), then (3,0,24), and repeat at m=30.",
    "why": "57 supplies the missing 46-to-06 turn. The first choice also has an explicit nonsplitting configuration for the 14-row. Fixing the distance from the highest 07-exponent makes an infinite range of k inexpensive to test without setting 07=1.",
    "compute": "Put Q_h(k)=35^m·[z^h](26+z·02)^r(26+(1+e)z·02)^v(1+z·05)^k, where 05=(a+e)/d and 02,26 are obtained by Ptolemy. Then [f^(r+k−h)]F=e^(−r−v−k)Q_h(k). Each fixed coefficient of Q_h has degree at most h in k. Start at h=1,2 and h=r,r+1,r+2. Test 14-rows within Q_h and 07-rows across Q_(h−1),Q_h,Q_(h+1) wherever the direction remains uncertified. Isolate determinant roots exactly and test negative intervals for integers k≥1; for small k also scan the deeper layers.",
    "progress_signal": "At a negative integer evaluation, restore the e-shift −r−v−k and f-exponent r+k−h to obtain the six-coordinate center. Nonnegativity excludes the selected layers for every k≥1, not the whole support."
  },
  {
    "idea": "Merge the exposed-vertex and fixed-height amplifications of the known 07-row into one polynomial search. In T=(02,03,04,05,07,57), start with F₀=18²·28²·36⁴·38³·46⁵·68 and first add 38^N·46^(N²).",
    "why": "This starts from a known nonsplitting realization, and the first ray has determinant degree at most 38. The same coefficient tables can test other assignments of 0, N or N² extra copies without expanding the growing products.",
    "compute": "Let u=(0,3,−2,−4,−3,−5). For a common integral weight λ, write each amplified factor P_i=α_i X^v_i(1+R_i) at its unique maximizing term. For z=u+s e₅, compute C_s=Σ(∏binom(n_i,j_i))[X^z]F₀∏R_i^j_i. Only Σj_i·gap_i≤max λ(supp F₀)−λ(z) contributes, where gap_i is the smallest positive weight loss. For 38,46 use λ=exp(04)+exp(57): the leading terms are bf/(de), c/d in T=(a,b,c,d,e,f), and j₃₈+2j₄₆≤19. Isolate the roots of C₀²−C₋₁C₊₁ before moving to other common vertices or power assignments.",
    "progress_signal": "At N=0 recover (1444800,3066600,359000). A negative value at integer N≥1 gives center u+Σn_i v_i and the exact triple after multiplying each C_s by ∏α_i^n_i. A sign exclusion settles that translated row for the entire ray."
  },
  {
    "idea": "Test offset outer loads in the partial-mark extraction. In S=(03,36,06,02,35,68), take P=(15·24·25·17·18)^N·57^(4N), for even N=2,4,…,32.",
    "why": "This is a low-cost exact test outside both proved partial-mark families. The offset changes the Vandermonde count itself, rather than increasing powers on a row already known to satisfy a strict lower bound.",
    "compute": "For τ=±N/2 put h=5N/2+τ. Use the logged extraction with (A,B,C,D,E,F)=(N,N,N,4N,N,N), δ=3N, H=2N, k₁=N/2, k₂=N. Replace binom(m+g,m) by binom(m+g,m+τ): the two selected walk counts must now sum to m+τ. Omit infeasible counts. The resulting c_q is at (q+N−h,−3N,h−11N/2,−N/2,h−N,−2N), for 0≤q≤2N.",
    "progress_signal": "Cross-check the shifted extraction by direct Ptolemy multiplication at N=2. Then test every interior q with positive endpoints; only an exact negative determinant at the stated center is a hit."
  },
  {
    "idea": "Merge the two multinomial projections into a single exact lift test in T=(a,b,c,d,e,f)=(02,24,04,46,68,48). Amplify either 13=(a+b+c)/(ab) or 18=(af+b+c)/(ac).",
    "why": "This reduces the search dimension while retaining a rigorous route back to a finite A₆ certificate. Unlike ordinary specialization, the three projected entries are limits of entries in one genuine coordinate row with a common positive normalization.",
    "compute": "Write the amplifier as P=(ag+b+c)/D, with (g,D)=(1,ab) or (f,ac). For 13 take H on (35,17,15,57,07) with powers 1–4; for 18 take H on (13,57,35,17,15) with powers in {1,2,4}. For positive r,s,t in {1,2,4}, form G=H((r/t)c/g,(s/t)c,c,d,e,f) exactly. Scan d,e,f rows for the first kernel and c-rows for the second. For a projected failure centered at monomial Y, set n=(r+s+t)N and W=(ag)^(rN)b^(sN)c^(tN)/D^n. Extract the row of HP^n centered at WY: an H-term with a,b exponents A,B that projects to the requested entry receives weight multinomial(n;rN−A,sN−B,tN+A+B).",
    "progress_signal": "After division by multinomial(n;rN,sN,tN), the weight tends to (r/t)^A(s/t)^B. Thus a strict projected failure guarantees termination of exact doubling in N. Report only the finite N, six-coordinate center and unnormalized integer triple."
  },
  {
    "idea": "Try the distinct 56-ear lift with a fourth compatible factor. In (a,b,c,d,e,f)=(04,13,14,47,07,57), test W=28·35^m·58^k·25^s along 14, starting with m∈{24,30}, k∈{1,6}, s∈{2,5,9}.",
    "why": "28,35,58 realize all three turns at triangle 047, but without 25 each fixed 14-row has at most two entries. Adding 25 addresses that specific obstruction while retaining the ear exponent.",
    "compute": "Clear D=(abce)(acd)^m(de)^k(abcd)^s and substitute c=t, e=E/t, f=J/t. Then t^kDW=(U+tV)Q^m H^k(Q+tR)^s, where U=(a+d)(1+ab)+E, V=a+d+E, Q=d(1+ab)+E+aJ, R=d+E+aJ, H=E+(a+d)J. At fixed a,b,d,E,J exponents, scan the short t-row by integer multiplication, including absent midpoints.",
    "progress_signal": "For E,J exponents i,j, a negative minor at t-exponent h has numerator c-center h+i+j−k. Subtract the exponent vector of D and verify the resulting Laurent triple with f still independent."
  },
  {
    "idea": "Consolidate the remaining Rayleigh-motivated flips into one layer scan. From S=(a,b,c,x,y,z)=(03,36,06,02,35,68), test the flip sets {c}, {x,c} and {x,y} on the partial-mark support.",
    "why": "These flips can remove binomial factors or mix a and b in an actual initial seed. Rank them below the direction-specific nonsplitting tests: the reported Rayleigh difference −120 does not identify a deficient coordinate midpoint.",
    "compute": "Start with G=15·17²·18³·24·25²·57³ and powers G^m, m=1,2,3. The exchange numerators for c→38, x→13, y→46 are az+b, 1+a, 1+b respectively. Extract the full old layer at the flipped exponents, multiply by each exchange numerator raised to its old exponent, and negate those exponents in the new seed. Perform exact Laurent division before fixing z. Scan unresolved a,b,z rows and, for c→38, also compare adjacent 38-layers at identical surviving exponents. For {x,c}, vary the powers of 24, 24·57 or 17·18; for {x,y}, try powers (N,2N+r,3N,N+s,2N+s,3N+r) on (15,17,18,24,25,57), N=1,2,3 and 0≤r,s≤2.",
    "progress_signal": "Power the full product, not the reported bilinear slice. Keep only a strict deficit between positive endpoints two steps apart, with the other five exponents fixed, and reproduce its three integers directly in the flipped seed."
  }
]
