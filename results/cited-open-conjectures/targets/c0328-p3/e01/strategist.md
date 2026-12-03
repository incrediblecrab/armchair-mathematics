[
  {
    "idea": "For a=2, look for a plateau at an even degree in one of Pak–Panova’s exceptional rectangles.",
    "why": "Write G(r,s) for the Gaussian polynomial and H(r,s;k)=[q^k](1−q)G(r,s) for its coefficient increase. Up to the midpoint, H(2,d;k) is 1 at even k and 0 at odd k. Thus for b,c≥5, only a failure of strict increase at an even k can matter. The case a=1 is already ruled out: subtracting G(1,bc) subtracts 1 from every coefficient, preserving unimodality and nonnegativity.",
    "compute": "Test (b,c)=(5,6),(5,10),(5,14),(6,6),(6,7),(6,9),(6,11),(6,13),(7,10), with d=bc/2. Expand G(b,c)=prod_{i=1}^b (1−q^(c+i))/(1−q^i) through degree d and inspect every even k from 2 to d, not just the midpoint.",
    "progress_signal": "An even k with H(b,c;k)=0 certifies a left-half drop of exactly 1 in the difference; symmetry forces a later rise. An odd plateau is not a witness: for example, H(6,6;17)=H(2,18;17)=0."
  },
  {
    "idea": "In long rectangles of height 3 or 4, test the interval where one width restriction has taken effect but the other has not.",
    "why": "At k=c+1 the numerator of G(b,c) first affects its coefficients, while the numerator of G(a,d) does not intervene until k=d+1. When b is only one or two larger than a, the extra allowed part sizes may not compensate at every residue class in that interval.",
    "compute": "Use (a,b)=(2,3),(2,4),(3,4). Put g=gcd(a,b), c=at/g and d=bt/g; take every t≤600 with c≥b. Precompute P_r(n)=[q^n] prod_{i=2}^r (1−q^i)^(-1) through n=3600, setting P_r(n)=0 for negative n. Compute H(r,s;k) by summing (−1)^|S| P_r(k−sum_{i in S}(s+i)) over subsets S of {1,…,r}. Check c<k≤min(d,floor(bc/2)) first, then the remaining left-half degrees.",
    "progress_signal": "Report (a,b,c,d,k) and the two exact integers H(b,c;k)<H(a,d;k). A clean scan covers every admissible width in these three families through the stated parameter bound, without assuming that small-width behavior persists."
  },
  {
    "idea": "For a=3, search for a strictly positive increase that is nevertheless too small, even when the larger Gaussian polynomial is strictly unimodal.",
    "why": "Strict unimodality only guarantees H(b,c;k)≥1 for 2≤k≤floor(bc/2). At k=d, H(3,d;d) already equals the number of nonnegative solutions to 2x+3y=d, which can exceed 1. Unlike the plateau test, both Gaussian coefficients could rise at the offending degree.",
    "compute": "Take 5≤b≤20, b≤c≤180, 3 dividing bc, and d=bc/3; exclude the nine exceptional rectangles above. Compute H(b,c;k) from the truncated Gaussian product. With h(n)=#{(x,y)≥0: 2x+3y=n}, zero for n<0, the exact thin-rectangle increase on the left half is H(3,d;k)=h(k)−h(k−d−1)−h(k−d−2)−h(k−d−3). Check k=d first, then every c<k≤floor(bc/2) where this value is at least 2. Degrees k≤c cannot fail because the larger denominator allows all the same part sizes 2 and 3.",
    "progress_signal": "A pair 1≤H(b,c;k)<H(3,d;k) is an exact certificate even though neither polynomial has a plateau there. If all three searches are clean, the evidence favors the quoted statement; bounded scans are not a proof for a=2 or 3."
  }
]
