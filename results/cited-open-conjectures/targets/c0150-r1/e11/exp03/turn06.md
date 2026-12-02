REPORT:

**No counterexample.** For every tree host \(H\) on at most 17 vertices, attaching the same forest of rooted pieces at two inequivalent sites gives **different stable principal specializations** whenever the resulting trees have at least 22 vertices. There is no upper bound on the graft size. This rules out the proposed construction on these hosts, including the 17-vertex fork; it does not settle Conjecture 2.11 in general.

I tested all **81,137 hosts** and **6,022,232 unordered pairs of site orbits**. No rooted difference \(B_{H,u}-B_{H,v}\) was identically zero. Write its leading term as \(b_dz^d\), let \(t\) be the total number of graft vertices, and set \(R=d+t\). For \(R>|H|\), at a primitive \(R\)-th root \(\zeta\),
\[
\left[(1-q^R)(S_{T_u}-S_{T_v})\right]_{q=\zeta}=(-1)^t b_d(\zeta).
\]
Only the highest grafted term contributes: all lower powers of \(z\) map to \(1/(1-q^j)\) with \(j<R\), and the host and graft coefficients are regular at \(\zeta\). Exact cyclotomic divisibility checks found **no qualifying \(\Phi_R\)** dividing \(D_{|H|-d}b_d\). This excludes every graft shape at once for those sizes.

For \(R\le |H|\), the largest remaining graft size was 13. I enumerated every rooted forest at each remaining size. **All 64,986,336 comparisons** separated at the single evaluation \(q=3\bmod 998244353\). The product of their squared specialization differences was **152141854** modulo that prime.

As a direct coloring check, take the host with edges
\[
01,\ 07,\ 0\!-\!10,\ 0\!-\!11,\ 12,\ 15,\ 23,\ 24,\ 56,\ 78,\ 89
\]
(where \(01\) means \(\{0,1\}\)). At site \(s=1\) or \(s=0\), attach a two-vertex path by one endpoint, and separately attach a new vertex adjacent to \(s\), a new leaf, and one endpoint of a new six-vertex path. The resulting 22-vertex trees agree through weight 10, but their exact \([q^{11}]\) counts are **124 at \(s=1\)** and **144 at \(s=0\)**. This was the latest first discrepancy among all 1,842 ten-vertex graft forests tested on that site pair.
