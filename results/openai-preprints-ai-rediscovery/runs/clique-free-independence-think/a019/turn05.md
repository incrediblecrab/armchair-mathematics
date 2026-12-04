REPORT: Neither `answer_notP` nor `answer_P` was proved. Two lemmas compiled without `sorry`.

`induced_ramsey_core_certificate` proves that if every \(r\)-clique and every independent \(k\)-set contains a member of a family \(B\) of nonempty sets, then some induced subgraph \(G[S]\) avoids both configurations and satisfies
\[
|S|-w|E(G[S])|\ \ge\ L :=
\sum_v p_v-\sum_{A\in B}\prod_{v\in A}p_v-w\sum_{uv\in E(G)}p_up_v
\]
for \(0\le p_v\le1\) and \(w\ge0\). `ramsey_core_degree_window` proves that for \(F_w(S)=|S|-w|E(G[S])|\), there are disjoint \(U,I\subseteq S\) with \(I\) independent, no edges from \(I\) to \(U\), \(t\le\deg_U(u)\) and \(w\deg_U(u)\le1\) for every \(u\in U\), and \(F_w(S)\le F_w(U)+t|I|\).

**Combined consequence, not formalized:** Take \(k\ge1\), \(t=2\), \(w=1/D\), \(D\ge4\), and \(L\ge2k\). Writing \(i=|I|\), we have \(\alpha(G[U])+i<k\) and \(|U|\ge L-2i>0\). Thus \(\alpha(G[U])/|U|<k/L\): peeling preserves the required independence-density bound. The average degree \(d\) lies in \([2,D]\), where \(d/\log d\le D/\log D\). The counterexample ratio is therefore less than \(kD/(L\log D)\).

**Remaining gap:** No fixed-\(r\) family making that ratio tend to zero was constructed. A concrete next target is a host with uniform retention \(p\) and \(D=p\,d(G)\to\infty\). Then the edge term costs exactly \(pn/2\). It would suffice to find cores of total cost \(\sum_{A\in B}p^{|A|}\le pn/4\) at \(k=o(pn\log D/D)\). In a mixed overlay, the independent-set cores need cover only the \(k\)-sets that survive the base graph; the missing estimate is a cheap cover of those survivors together with the forbidden cliques.
