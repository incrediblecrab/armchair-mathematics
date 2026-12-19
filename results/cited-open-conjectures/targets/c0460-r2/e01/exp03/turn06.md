REPORT:

**No counterexample was found.** All 67,058 marked-pattern cases in the initial search were ruled out for **every** legal integer gap vector. The fan templates are ruled out for all parameters described below. The Gray-chord results also point against the hypothesis, but do not settle unrestricted large-span chords or the conjecture for general graphs.

The rejection certificate was \(S=n-2R=\sum_{uv\in E}(1/\sqrt{d_u}-1/\sqrt{d_v})^2\). A spanning tree with \(k\) leaves gives \(2\mathrm{rad}\le n-k+2\), so **\(S\le k\) implies \(R\ge\mathrm{rad}-1\)**. Exact rational bounds gave \(S\le2\) in 65,902 cases; explicit spanning-tree leaf counts rejected the remaining 1,156.

- **Two-hub paths and cycles:** With \(T\ge2\) tips, each joined to one or both hubs, the tree retains at least \(\max(2,T-2)\) leaves. For \(T\ge11\), \(S\le(3T+11)/5\le T-2\). All 7,764 degree signatures checked for \(2\le T\le10\) also passed. This includes the alternating open rim.
- **Balanced staggered rims:** For \(h\) cells of \(f\) tips in the tested construction, \(k\ge\max(h,hf-2h+2)\). For \(f\ge8\), \(S/h\le3f/5+1\le f-2\); exact per-cell degree counts settled \(1\le f\le7\).
- **Gray chords:** The leaf certificate covers every chord subset through cube dimension 16, and every dimension when circular chord span in the marked order is at most 32,767.

Direct radius maximization showed why redistributing length did not help. Take marks \(0,\ldots,63\) cyclically, add chords \(2j\!-\!(2j+3\bmod64)\) for \(0\le j<32\), and start every gap at length two. With \(e\) added units, \(R=128/\sqrt6+32/3+e/2\). The maximum radii for \(e=0,1,2,3\) were **25, 25, 25, 26**. At \(e=3\), exactly 32 of 45,760 gap vectors attained 26, including one extra unit on each gap starting at \(63,0,1\); all others had radius 25.

The highest-degree stress test exposed a limitation of the **filter**, not a counterexample. At dimension 8,191, with \(N=2^{8191}\) marks and all gaps of length two, \(S>3N/2\) exceeded every spanning tree’s leaf count. Yet for arbitrary gaps, writing \(E=\sum_i\max(0,L_i-2)\), an explicit center bound gave \(\mathrm{rad}\le49{,}071+\lceil E/2\rceil\), while the rim edges alone gave \(R\ge N/8191+E/2\). The chords that made the degree imbalance large also kept distances too short.
