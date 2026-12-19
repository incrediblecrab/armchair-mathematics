REPORT:

The leaf screen rules out **every counterexample in the proposed families**, regardless of corridor lengths. The hypothesis succeeds as an exclusion criterion; it does not settle \(R\ge\mathrm{rad}-1\) for arbitrary graphs.

The exact computation checked all **71,233 nonempty subdivision masks** on \(K_3,\ldots,K_6\) and \(C_k\square K_2\) for \(k=3,4,5\). For \(m\) subdivided links, the minimum over masks of the best tested tree’s protected-leaf count divided by \(m\) was respectively \(1/3,1/2,3/5,2/3\) for the cliques and \(4/9,5/12,2/5\) for the ladders. Every ratio exceeded \(S/m\), where \(S=n-2R\).

The exclusion extends to **all parameters**. A spanning tree with \(\ell\) leaves has diameter at most \(n-\ell+1\), so
\[
R-(\mathrm{rad}-1)\ \ge\ (\ell-S)/2.
\]
On a \(d\)-regular core, each subdivided link contributes exactly \(a_d=(1-\sqrt{2/d})^2\) to \(S\), independent of length. Each such link omitted by a core tree supplies a distinct internal leaf by attaching its interior from just one end. On \(K_q\), a uniform star omits each link with probability \(1-2/q>a_{q-1}\) for \(q\ge3\), since \(a_d\le1-2/d\) for \(d\ge2\). On the circular ladder, the tested tree mixture omits each rail link with probability \((k+3)/(4k)\) and each rung with probability \((k-1)/(2k)\), both at least \(1/4>a_3\). Thus in either family some tree has at least \(S\) protected leaves.

Bundling preserves the certificate. For a new length-\(L\ge2\) path between core endpoints, the old Randić weight lost at an endpoint of degree \(d\) is at most \(d(1/\sqrt d-1/\sqrt{d+1})<1/(2\sqrt{d+1})\), less than the new endpoint edge contributes. Hence \(\Delta R>(L-2)/2\) and \(\Delta S<1\), while attaching the path interior from one end adds one protected leaf without disturbing earlier ones. This also covers bundled cycles and book necklaces by starting from their base cycle, where \(S=0\).

For a concrete certificate, take \(K_4\) on \(0,1,2,3\), replace \(01\) by **16** internally disjoint length-two paths and \(23\) by **one**, and retain the four cross edges. The exact result is \(n=21\), \(R=16/3+5\sqrt6/9\), and \(S=31/3-10\sqrt6/9\). The tree using cross edges \(02,03,12\) and attaching the 17 internal vertices to \(0\) or \(2\) has **19 leaves**. No corridor-length search is needed.
