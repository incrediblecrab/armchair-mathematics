[
  {
    "idea": "Extend the exact insertion-order screen into the narrowest known margin band, then convolve only the triples it does not certify.",
    "why": "No negative coefficient is known; the evidence favors the conjecture. This is the cheapest direct search: degree 42 needs width 41, just one column beyond the existing width-40 table, and the observed diagonal minima give explicit larger targets.",
    "compute": "Recover p(s,k) by differencing adjacent exact Gessel cumulative counts. First target d=42 on 129≤m=n≤601 and d=42,…,53 at (144,145). Then take 21≤k≤32, m=floor(4k²/3), and test either n=m+g with g=0,1,2 and |d−(2k+1)|≤2, or n=floor(4(k+t)²/3) with t=1,3 and |d−(2k+t)|≤2. Skip settled triples throughout. On each new rectangle check the log's two adjacent h orderings and width-odds inequality by integer cross-products. For each uncovered target compute A=Σ_i p(m−1,i)p(n+1,d−i) and B=Σ_i p(m,i)p(n,d−i).",
    "progress_signal": "A passing rectangle clears every target it contains through degree one greater than its width limit. A failed local ordering only directs the search: report a counterexample solely as (m,n,d,A,B) with A<B."
  },
  {
    "idea": "Certify the first open degree d=13 for all lengths by separating adjacent fixed-width growth rates; then extend through d=17.",
    "why": "One bounded-width tail certificate covers every length gap. Starting with widths through 12 keeps the first result independent of the more expensive checks at widths 13–16.",
    "compute": "Try K=12, then up to 16, at N=512,1024,2048,4096. For 2≤k≤K check the log's exact moment conditions H_N(k)>0, H_N(k)≥C_N(k), H_{N+1}(k)≥k²(k−1)²H_N(k), and check h_N(k)≥(k−1)². Verify the three local orderings on the remaining finite prefix. In the tail, column log-convexity makes q_s(k)=p(s+1,k)/p(s,k) nondecreasing and p(s,k)≤k^(2s) bounds it by k². Thus q_s(k)≥h_N(k)≥(k−1)²≥q_s(k−1). This orders the odds and makes p(s,k−1)/p(s,k) nonincreasing, so h_s(k) is nondecreasing in size and remains above h_s(k−1).",
    "progress_signal": "Passing through width K certifies every remaining coefficient of degree at most K+1 by reflected pairing. A failed moment or separation test is inconclusive."
  },
  {
    "idea": "Close the first open deficit r=33, then extend through r=63, using univariate hook polynomials for every gap.",
    "why": "After insertion cancellation the two deficits sum to r−1. A reflected pair needs only comparisons within that strip; an unpaired long width j>m−1 needs only h_n(j)≥h_j(j)=2j−1. There is no gap variable to interpolate.",
    "compute": "Write b_a(s)=p(s,s−a) and E_a(s)=b_{a+1}(s+1)−b_{a+1}(s), so h_s(s−a)=E_a(s)/b_a(s). For a strip 0≤a≤r−1, cross-multiply the two adjacent h orderings and the adjacent width-odds inequality on supported cells. Use the existing exact prefix through size 128. From s=128 the required hook polynomials are stable even at r=63; for a comparison based at deficit a, its numerator has degree at most 4a+3. Test forward differences through that order at 128. If a difference is negative, isolate the polynomial's real roots and check its sign on the integer intervals instead.",
    "progress_signal": "Nonnegative comparison numerators certify the whole deficit for arbitrary m≤n. Reuse the strip when increasing r; only an actual negative full convolution, not a negative Newton coefficient, refutes the conjecture."
  },
  {
    "idea": "Decide complete near-diagonal rays at d=42,43 with an exact stopping rule.",
    "why": "Unlike a finite parameter scan, this search must eventually either find a witness or certify the tail. It costs more rows but does not depend on the conjectured insertion orderings.",
    "compute": "Take g=0,1 first, then 7,8; put u=m−1, n=m+g. With M(s,i)=Σ_{k≤i}p(s,k), form C_l(u)=Σ_{i+j=l; i,j≥1}[M(u,i)M(u+g+2,j)−M(u+1,i)M(u+g+1,j)]. Set S=C_d+C_{d−2}, T=2C_{d−1}; exactly A−B=S−T. Symmetrizing the unitary moments gives nonnegative weight (X−Y)(X^(g+1)−Y^(g+1))/2 on (XY)^u. Hence S is log-convex and T(u+1)≤K T(u), where K=floor((d−1)²/4)². Scan until S(u)≥T(u)>0 and S(u+1)≥K S(u); the support of C_d reaches floor(d²/4)²>K.",
    "progress_signal": "The two stopping inequalities certify every later point on that ray. Check its unsettled prefix exactly; any S<T identifies the triple at which to report A and B."
  },
  {
    "idea": "Test just the weaker envelope h_s(k)≥2k−1 where it would lower the degree cutoff to 2m−2.",
    "why": "At d≥2m−2 every supported long width j satisfies j≥m−1. The envelope would therefore dominate the known short-side upper bound 2m−3 split by split, without odds or reflected-pair tests.",
    "compute": "For fixed widths 2≤k≤32 put a=2k−1, c=(k−1)², U_s=M(s,k), V_s=M(s,k−1). Find N with L=U_{N+1}/U_N>max(a,c) and (L−a)U_N≥max(0,c−a+1)V_N. Moment growth then propagates the envelope; check k≤s<N directly. For unresolved near-top widths use the cheaper scalar hook test: at deficit b≤64 check E_b(s)−(2s−2b−1)b_b(s)≥0 directly for b+1≤s<2b+2, then by forward differences through degree 2b+1 at 2b+2.",
    "progress_signal": "The width test through 32 settles the new degree cutoff for 11≤m≤18, since j≥33 already suffices there. The hook test through deficit 64 settles the same cutoff for 33≤r≤65; skip deficits already certified in full."
  },
  {
    "idea": "Search the central hook-validity crossing before attempting larger moving-deficit searches.",
    "why": "This is a low-row-cost test of a specific loss: at m=2t−1 the stable extrapolation overcounts b_t(m−1) by Catalan(t−1)² but gives b_t(m) correctly. The loss is at a central split, where compensation must be measured rather than assumed.",
    "compute": "Take 65≤t≤88, 1≤a≤8, 0≤g≤4, m=2t−a, n=2t−1+g, d=m+n−2t. Only rows through 180 are needed. For unsettled triples use actual Gessel counts, not extrapolated hooks, in A=Σ_{j=0}^{2t}b_j(m−1)b_{2t−j}(n+1) and B=Σ_{j=0}^{2t}b_j(m)b_{2t−j}(n).",
    "progress_signal": "A<B certifies the crossing survives all neighboring splits. Otherwise the exact sweep excludes this finite family, regardless of the central loss."
  },
  {
    "idea": "Test the gap where half the insertion weight first loses its reflected split.",
    "why": "This selects an off-diagonal gap by exact mass rather than by a guessed crossover. Reuse the hook counts from the deficit-strip test and run it only where that test has not settled the coefficient.",
    "compute": "For 24≤t≤32 take m=t² and r=2t+1. At each g=0,…,r−1 set w_b=b_{r−1−b}(m−1)b_b(m+g) for 0≤b<r. Find the first g* with 2Σ_{b≤g}w_b≥Σ_b w_b; precisely those b≤g lack a reflection. For gaps within two of g* in range, take n=m+g, d=m+n−r and convolve the actual hook-square counts at total deficit r for both products.",
    "progress_signal": "The majority threshold selects candidates only. The exact full A and B decide each one; this extends the moving-deficit search beyond the reported diagonal tests."
  },
  {
    "idea": "Search the typical-width band with both near-diagonal and fluctuation-scale length gaps.",
    "why": "These families probe a different regime from the narrower widths at the observed diagonal minima. Their motivation is asymptotic, but the parameter choices and coefficient tests are exact; the larger row cost makes them lower priority.",
    "compute": "First take 16≤t≤32, 0≤a≤2ceil(t^(1/3)), (m,n,d)=(t²+2t−a,t²+2t+a,4t), starting at (288,288,64). For a wider gap start at t=3 with m=t⁶+1, n=m+a t⁴, d=4t³+a t+b, a=0,1,2 and |b|≤4t. Compute both full integer convolutions from Gessel rows, sharing rows across neighboring degrees.",
    "progress_signal": "The first wider-gap band is (m,n)=(730,811), 99≤d≤123. A negative split or an insertion spike is insufficient; retain only A<B as a witness."
  }
]
