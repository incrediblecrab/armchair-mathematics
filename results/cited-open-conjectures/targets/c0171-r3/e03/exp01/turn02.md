REPORT:

**The nonbridge-deletion restriction does not force enough unmarked spanning-tree leaves.** The marked inequality fails by exactly \(3\) on the following graph. This is not a counterexample to \(R\ge\mathrm{rad}\).

Take \(H=K_{15,225}\) with sides \(A,B\), where \(|B|=225\). Mark every vertex of \(B\) and attach one private leaf to each. No mark is a cut vertex of \(H\), and every core edge is a nonbridge. All core edges are equivalent by symmetry; for any one of them, exact recomputation gives
\[
R(G-e)-R(G)=\sqrt{14}+\frac{29\sqrt{15}}{225}-\frac{127}{30}
>\frac{2909}{432000}>0.
\]

Every spanning tree of \(H\) needs an internal vertex of \(A\) to connect distinct vertices of \(B\), so it has at most \(14\) unmarked leaves. This bound is attained: join one vertex of \(A\) to all of \(B\), then join the other \(14\) vertices of \(A\) to one vertex of \(B\). Thus \(L(G)=225+14=239\). The marked vertices contribute credit \(1575/16\), while \(Q_{\rm core}=1815/16\), giving the exact shortfall
\[
(2+Q_{\rm core})-(14+1575/16)=3.
\]
For \(H=K_{15,t^2}\) with the same marking, the shortfall is \(3+t(t-15)/2\): it was \(-4,3,11\) at \(t=14,15,16\), respectively. All three passed the strict deletion filter.

**The radius check rules out these candidates.** Every vertex of \(A\) has eccentricity \(2\), every vertex of \(B\) has eccentricity \(3\), and every pendant has eccentricity \(4\). At \(t=15\), the edge sum is \(R=3375/60+225/4=225/2\), so \(Q=465-2R=240\). Although \(240>L-2=237\), it is well below \(n-2\mathrm{rad}=461\). The proposed spanning-tree implication is false; the paper’s statement remains unresolved.
