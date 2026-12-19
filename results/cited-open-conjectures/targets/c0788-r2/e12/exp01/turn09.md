REPORT:

**No eight-height profile with maximum row size 5, 6, or 7 survives as the selected direction of a 37-point counterexample in \(C_{18}^2\).** The search covered all 436 affine orbits of eight-height supports. No profile had \(S(y)=0\).

| Maximum row size | Affine profile orbits | \(S(y)<0\) | Profiles left by row tests | Mod-3 refinement cases passing \(3S(y)\le H\le0\) | Cases still live |
|---:|---:|---:|---:|---:|---:|
| 5 | 48,746 | 137 | 0 | 0 | 0 |
| 6 | 10,280,948 | 29,374 | 12 | 696 | 0 |
| 7 | 101,859,956 | 424,062 | 120 | 20,208 | 0 |

The row tests used restricted-sumset bounds computed over squarefree row masks. For the remaining 132 profiles, the mod-3 search covered 58,698 anchored refinement cases after symmetry reduction. It pruned a partial assignment only when its score interval missed the closed interval \([3S(y),0]\), and evaluated \(H\) exactly at each visited leaf.

**Every one of the 20,904 triple-score passes forced an 18-point zero sum.** In each case the computation found occupancies \(k_{y,r}\) of the cells \(x\equiv r\pmod3\) with total 18, height sum zero modulo 18, and \(\sum k_{y,r}r\equiv0\pmod3\). Writing \(x=r+3t\), it verified that the available \(t\)-sums cover all of \(C_6\): for each \(d=2,3,6\), the sum over cells of the minimum projected restricted-sumset size minus one was at least \(d-1\). Kneser’s theorem then guarantees the particular lift needed to make the horizontal sum zero. No mod-6 direction-block refinement was needed.

This rules out the eight-height route, not the conjecture. Combined with the earlier reported exclusions, a counterexample at \(n=18\) would need **at least nine occupied heights in the selected direction**.
