{
  "reduction": "No counterexample is certified. The evidence favors the bound; s=4 is the first open exponent, not one known to fail. Write d=p^s−kq^s, D=|d|, M=min(p^s,kq^s), c=M+D and R=M²/(Dpkq)³. Exactly R=(M/c)(pq)^(s−3)/(k²D³), excluding s≤3; q=1 is excluded by M≤k. At s=4, square k=h² is also excluded: squaring both terms of the quadratic presentation multiplies its R by min(p²,hq²)²/[h³(p²+hq²)³]<1. For nonsquare k, the quartic test reduces to q⁴ dividing p⁴−d, k=(p⁴−d)/q⁴≥2, gcd(p,kq)=1, and just one integer comparison: q⁹>D³p³(p⁴−D) if d>0, or p⁵q⁹>D³(p⁴+D)³ if d<0. A strict hit automatically gives a convergent by Legendre's criterion.",
  "extreme_profiles": "Take q as size parameter and fix s. Along prospective hits M/c→1, since R>1 implies D<M^(2/3)/(pkq). If k∼Kq^κ and D∼Lq^δ, then p∼K^(1/s)q^(1+κ/s) and R∼K^(−1−3/s)L^(−3)q^E, where E=2(s−3)−(1+3/s)κ−3δ. Thus E>0 wins asymptotically, E<0 loses, and at E=0 the coefficient decides unless it equals one. At degree four the frontier is 7κ+12δ=8, with winning coefficient K⁷L¹²<1. Its endpoints are bounded k with D of order q^(2/3), and bounded D with p of order q^(9/7). These are targets, not existence claims: Roth excludes infinitely many hits for fixed k,s. There is also a reason not to seek a growing polynomial identity: for pairwise coprime polynomial terms, polynomial abc gives max(deg(p^s),deg(kq^s))≤deg(dpkq)−1, forcing R→0 in every such nonconstant family. The search is for exceptional integer parameters.",
  "families": [
    {
      "idea": "Quartic negative unit defect with a single prime-power denominator: q=ℓ^m, ℓ≡1 mod 8, d=−1.",
      "why": "This realizes the smallest possible D without splitting q across several factors. The required short numerator is one of only four residues, regardless of how large q becomes.",
      "compute": "Lift the four roots of x⁴≡−1 mod ℓ to mod ℓ^(4m) by Hensel lifting. For each least positive residue p, set k=(p⁴+1)/q⁴. Coprimality is automatic and k cannot be square because p⁴+1 lies strictly between consecutive squares. Compute R=p⁵q⁹/(p⁴+1)³. No later representative can win, since R<q⁹/p⁷.",
      "progress_signal": "Track p/q^(9/7), not merely D. If p∼Bq^(9/7), then R→B^(−7); the exact winning certificate is p⁵q⁹>(p⁴+1)³."
    },
    {
      "idea": "Quartic positive unit defect with odd q: allocate q=uvw across p−1, p+1 and p²+1.",
      "why": "Unlike negative unit defect, this branch needs three growing blocks. The factors of p⁴−1 are pairwise coprime away from 2. Since u⁴≤p−1, v⁴≤p+1 and w⁴≤p²+1, a hit with q⁹>p³(p⁴−1) forces each of u,v to be at least (1−o(1))p^(1/36) and w at least (1−o(1))p^(5/18). A search using only one or two odd primes in q therefore misses the asymptotically viable profile.",
      "compute": "Choose pairwise coprime odd u,v,w, with every prime of w congruent to 1 mod 4. Combine p≡1 mod u⁴, p≡−1 mod v⁴ and each root of p²≡−1 mod w⁴ by CRT. Test the least positive p, retain k=(p⁴−1)/q⁴≥2, and compare (uvw)⁹ directly with p³(p⁴−1).",
      "progress_signal": "If u∼A p^i, v∼B p^j and w∼C p^h, then R∼(ABC)⁹p^[9(i+j+h)−7]. Target i+j+h≥7/9, subject to i,j≤1/4 and h≤1/2; on the boundary the coefficient is (ABC)⁹."
    },
    {
      "idea": "Quintic positive defects on moduli where fifth powering is invertible, extending the Reyssat near miss.",
      "why": "For odd q with gcd(5,φ(q⁵))=1, every unit defect gives exactly one numerator residue. This tests growing defects as well as d=2 without scanning k. Every positive-defect hit here has d³<q⁴: a hit has d<p⁵/2, p>2^(1/5)q and d³p³(p⁵−d)<q¹².",
      "compute": "For 0<d³<q⁴ with gcd(d,q)=1, compute e=5^(−1) mod φ(q⁵) and the least positive p≡d^e mod q⁵. Set k=(p⁵−d)/q⁵; require k≥2, k not a fifth power and gcd(p,d)=1. Compare q¹² with d³p³(p⁵−d). No p≥q⁵ can win in this range.",
      "progress_signal": "For d∼Lq^δ and p∼Bq^β near balance, R∼L^(−3)B^(−8)q^(12−3δ−8β). At d=2 the boundary is p∼2^(−3/8)q^(3/2). The supplied q=9, p=23 gives exactly R=4782969/10609624<1, not a witness."
    },
    {
      "idea": "Let the exponent grow instead of the denominator: fix p/q=3/2 and take k_s nearest to (3/2)^s.",
      "why": "This tests a different extreme, invisible in fixed-degree power laws. The statistic is z_s=||(3/2)^s||, the distance to the nearest integer. Since 2≤k_s<2^s for s≥4, irrationality is automatic.",
      "compute": "Compute r_s=3^s mod 2^s and take d_s=r_s if 2r_s<2^s, otherwise d_s=r_s−2^s. Set k_s=(3^s−d_s)/2^s and discard 3 dividing k_s. The exact certificate is min(3^s,3^s−d_s)²>(6k_s|d_s|)³.",
      "progress_signal": "Here R∼1/(216·3^s z_s³). If z_s∼L exp(−λs), the critical rate is λ=log(3)/3, with L<1/6 winning at that rate. An exceptionally small ordinary fractional part is not enough: it must beat this exponentially shrinking threshold. Mahler's theorem rules out infinitely many such exponents, not an isolated one."
    }
  ]
}
