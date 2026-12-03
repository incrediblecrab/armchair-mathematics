{
  "reduction": "No counterexample is established. Degree 4 is the first degree not ruled out, not a degree in which failure is known. Write D=|p^s−kq^s|, M=min(p^s,kq^s), P=Dpkq and R=M²/P³. Since M²≤k(pq)^s, R≤(pq)^(s−3)/(D³k²)<1 for s=2,3. In degree 4 the exact winning tests are q⁵>D³p³k for positive defect and p⁵>D³k³q³ for negative defect. Both require D³k^(7/4)<q². It suffices to consider nonsquare k in degree 4: if k=h², factoring p⁴−h²q⁴ gives a strictly smaller score than the degree-2 presentation of the same convergent. For any proposed win, coprimality and irrationality still need checking, but convergence does not: R>1 implies |p/q−k^(1/s)|≤D/(qp^(s−1))<1/(kq²p^(s/3))≤1/(2q²).",
  "extreme_profiles": "Take q as the size parameter. In degree 4, if k∼Kq^κ and D∼Hq^δ with D=o(kq⁴), then p∼K^(1/4)q^(1+κ/4), M∼Kq^(4+κ), P∼HK^(5/4)q^(2+δ+5κ/4), and R∼q^(2−3δ−7κ/4)/(H³K^(7/4)). Thus a realized profile wins eventually below the line 3δ+7κ/4=2 and loses above it. On the line it wins if H³K^(7/4)<1; if the coefficient is exactly 1, use the signed integer test. The intercepts are δ=2/3 and κ=8/7. The formal optimum of constant k and D cannot persist: for fixed irrational quartic root, Roth gives D≫q^(2−ε) for every ε>0. Nor can a primitive nonconstant polynomial identity produce an asymptotic win: polynomial abc gives max(deg(p⁴),deg(kq⁴))<deg(Dpkq). This favors searching for isolated exceptional divisibilities rather than extrapolating a polynomial near-miss. The evidence supports the bound in the tested ranges only.",
  "families": [
    {
      "idea": "Quartic positive square defects d=h²: enumerate coprime odd denominator factors r≥t with q=rt>100000, rather than enumerating h.",
      "why": "Every odd prime power in q goes wholly to one of p²−h and p²+h, since their gcd divides 2. In some order these factors are ur⁴ and vt⁴, with k=uv and |ur⁴−vt⁴|=2h. A win requires h⁶k^(7/4)<q², hence 4hv<4q^(8/7)<r⁴ in this range. Therefore u/v, in lowest terms, must be a continued-fraction convergent of the rational number t⁴/r⁴. This covers all positive square defects at these odd denominators, not just preselected h or k.",
      "compute": "For each convergent U/V of t⁴/r⁴ try (u,v)=g(U,V) for g=1,2; these are the only possibilities because gcd(u,v) divides 2. Set X=ur⁴, Y=vt⁴. Require (X+Y)/2=p² to be an integer square and h=|X−Y|/2 to be a positive integer. Put k=uv, check k≥2 nonsquare and gcd(p,kq)=1, then test q⁵>h⁶p³k.",
      "progress_signal": "Only a Euclidean algorithm's list of ratios is needed per split. Prioritize a small nonzero |X−Y| together with a square half-sum: neither property alone suffices. The exact score to retain is q⁵/(h⁶p³k)."
    },
    {
      "idea": "Quartic negative defects d=−mh² for m=1 or 2: take primitive integer pairs (a,b) with odd q=a²+mb²>100000.",
      "why": "In the norm-Euclidean ring Z[√−m], the factors p²±h√−m are coprime above every prime of q. Thus every odd-denominator winner of this shape admits p²+h√−m=(a+b√−m)⁴(u+v√−m), with k=u²+mv². Unlike a sieve for a prescribed defect, one pair (a,b) tests all h and k through a short list.",
      "compute": "Write (a+b√−m)⁴=A+B√−m. If |A|≥|B| enumerate −v/u among the convergents of B/A; otherwise enumerate −u/v among those of A/B. Try both overall signs of each primitive pair and include the primitive axis vectors. This is exhaustive for wins: gcd(u,v)=1, h=|Av+Bu|, and m³h⁶k^(7/4)<q² implies 2h·max(|u|,|v|)<2q^(4/7)<max(|A|,|B|), by A²+mB²=q⁴. Require Au−mBv=p² to be a positive square, h>0, k≥2 nonsquare and gcd(p,kq)=1. Test p⁵>m³h⁶k³q³.",
      "progress_signal": "The useful event is a small nonzero linear remainder |Av+Bu| whose companion Au−mBv is a square. Rank survivors by p⁵/(m³h⁶k³q³), not by the remainder alone. No factorization of q is needed."
    },
    {
      "idea": "Quintic defect d=2 with q=3ⁿ: read all large parameters from the digits of one 3-adic fifth root.",
      "why": "The fifth-power map is bijective on units modulo 3^(5n). A win requires 8p³(p⁵−2)<q¹², hence p<q^(3/2); only the least positive residue of the unique fifth root of 2 can work. For p∼Cq^α the score is asymptotic to q^(12−8α)/(8C⁸), so the critical profile is α=3/2 with C=2^(−3/8).",
      "compute": "For a chosen N≥8, Hensel-lift the root 2 modulo 3 to x modulo 3^(5N) once. For every 8≤n≤N set q=3ⁿ, p=x mod 3^(5n), k=(p⁵−2)/q⁵. Reject even p, k<2 and perfect fifth-power k. The exact certificate is q¹²−8p³(p⁵−2)>0.",
      "progress_signal": "A candidate needs roughly the top 3.5n of its 5n ternary digits to vanish. A single lift checks every such digit gap through N. The known n=2 gap gives Reyssat's exact R=4782969/10609624<1; it validates the formula but gives no reason for the gap to persist."
    }
  ]
}
