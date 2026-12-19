[
  {
    "idea": "Test diagonal pairs m=n at even degrees d=2k, where the balanced LIS split k+k can contribute negatively.",
    "why": "At n=4 and k=2, the balanced contribution is 4·41−13²=−5, but the other splits contribute 44, leaving +39. The question is whether that compensation ever falls short.",
    "compute": "Scan 18≤n≤160 and 2≤k≤12. For exact LIS counts, set F_j(z)=Σ_s u_j(s)z^s/(s!)². Use the Toda recurrence for Gessel's determinants: F_{j+1}=(F_j(F'_j+zF''_j)−z(F'_j)²)/F_{j−1}, with F_0=1 and F_1=Σ_s z^s/(s!)². Starting F_1 through degree 184 leaves enough precision through j=23. Recover P_{s,j}=u_j(s)−u_{j−1}(s) and sum every split of 2k.",
    "progress_signal": "When the balanced contribution is −A<0, rank cases by the exact ratio R/A, where R is the sum of all other contributions. R/A<1 gives the certificate (n,n,2k,R−A); a negative balanced term alone does not."
  },
  {
    "idea": "Search for a strong-only failure in the bulk at odd total size S=m+n, where no diagonal test applies.",
    "why": "For fixed S and degree d, let B(m)=[x^d]P_m P_{S−m}. The conjecture requires B(m) not to rise as m moves inward toward S/2. An odd S is invisible to every m=n test, and the dominant LIS split can change between adjacent products.",
    "compute": "For odd S from 35 through 179, test 2≤m≤(S−1)/2 with S−m≤160 and 3≤d≤min(48,S−1). Extend the first computation to width 47, starting F_1 through degree 208. Compute B(m) by integer convolution: widths through d−1 suffice because both factors have zero constant term.",
    "progress_signal": "An inward rise gives the exact certificate (m,S−m,d,B(m−1)−B(m)). If there is no rise, the entire specified odd-total range is excluded at those degrees, not just the cases where the dominant split changed."
  },
  {
    "idea": "Test fixed deficits r=m+n−d below the leading degree, especially where shortening the smaller permutation removes an admissible Young diagram.",
    "why": "A permutation with LIS length s−a has RSK shape (s−a,μ) with μ a partition of a. A shape drops out when its tail no longer fits beneath the first row. Away from that threshold, fixed-tail tableau dimensions are polynomial in s, so this search need not impose an arbitrary upper cutoff on n.",
    "compute": "For 2≤r≤16, compute H_a(s)=P_{s,s−a} for 0≤a≤r by summing squared hook-length dimensions over admissible tails. Put C(s,t)=Σ_a H_a(s)H_{r−a}(t) and D=C(m−1,n+1)−C(m,n). For m≥2r+1, D is a polynomial of total degree at most 2r in u=m−2r−1 and g=n−m. Obtain its binomial-basis coefficients by forward differences on 0≤u,g≤2r. For each 2≤m≤2r, check m≤n<2r directly and use univariate differences starting at n=2r thereafter.",
    "progress_signal": "Nonnegative binomial-basis coefficients certify the whole corresponding integer range. A negative basis coefficient only directs the search: a counterexample requires explicit m,n with certificate (m,n,m+n−r,D) and D<0."
  }
]
