**None of the three proposed families can yield a counterexample.** In each family there is an edge \(e\) that cannot be forced in any matchable residual set of the required size. Thus, if the graph is \(k\)-extendable, deleting \(e\) preserves \(k\)-extendability. This rules out the proposed searches, not counterexamples elsewhere.

The literature I would use is classical: Tutte’s “The factorization of linear graphs” (1947) for the perfect-matching obstruction, Lovász and Plummer’s *Matching Theory* (1986) for matching methods, and Hirschfeld’s *Finite Projective Spaces of Three Dimensions* (1985) for spreads and point–plane duality. The exclusions below are deductions from those tools, not results I recall those sources stating.

**The common test.** Write \(P(S)\) for the number of perfect matchings of \(G[S]\). For \(e=xy\) to be indispensable, some \(S\) of size \(\nu-2k\) must satisfy
\[
P(S^c)>0,\qquad P(S)=P(S-\{x,y\})>0.
\]
Indeed, \(S^c\) is covered by a \(k\)-matching that stops extending after deletion of \(e\). Deletion cannot eliminate all \(k\)-matchings: even a perfect matching containing \(e\) has at least \(k\) other edges. Nor can deletion disconnect these dense candidates.

Suppose the positive equality holds. By Tutte’s theorem, deleting a set \(T\) of \(t\) vertices from \(G[S]-e\) leaves at least \(t+2\) odd components. Reinserting \(e\) must reduce that count to at most \(t\), so there are exactly \(t+2\), with \(x,y\) in distinct odd components. Each of the other \(t\) odd components lies in \(N_H(x)\cap N_H(y)\), and representatives from different ones form a clique in \(H=\overline G\). When \(t=0\), absorb any even components into one odd component: this partitions \(S\) into two odd shores with **only \(e\)** crossing in \(G\). In all three exclusions it suffices to rule out the positive equality, without testing \(S^c\).

**1. The \((24,6)\) construction: no \(A\)–\(D\) edge is indispensable.** The useful partition is into the two cliques \(X=A\cup D\) and \(Y=B\cup C\). Fix \(a\in A,d\in D\). Their cross-neighborhoods in \(G\) are disjoint: \(a\) sees all three vertices of \(C\), and \(d\) sees at least three vertices of \(B\).

Take any matchable 12-set \(S\) containing \(a,d\), and put \(m=|S\cap X|\). If \(m\) is even and at least four, match inside the two cliques, avoiding \(ad\). If \(m\) is odd and at least five, matchability supplies a cross edge; use it and pair the remaining vertices inside the cliques, again avoiding \(ad\).

That leaves \(m=2,3\). For \(m=2\), the ten selected vertices of \(Y\) omit only two, so both \(a\) and \(d\) can be matched across to distinct neighbors. For \(m=3\), the nine selected vertices of \(Y\) cannot miss the union of their cross-neighborhoods, of size at least six. Match one of \(a,d\) across and pair the rest internally. Thus even the planted witnesses for all nine \(A\)–\(C\) edges cannot make the graph minimal.

**2. The \((26,7)\) expansions: a root pair of codegree one always defeats minimality.** Fix a root vertex \(i\). Its eight nonneighbors must all be reached by the \(4\cdot3=12\) nonbacktracking two-step walks from \(i\). Hence some nonneighbor \(j\) has exactly one common neighbor \(h\) with \(i\). Take an expansion edge \(xy\) above \(ij\).

If \(xy\) were forced on a 12-set \(S\), the other copies of \(i,j\) would both be absent: swapping either pair of copies in a perfect matching would avoid \(xy\). The common \(H\)-neighbors of \(x,y\) are just the two copies of \(h\). Thus \(t\le2\); if \(t>0\), an additional odd component must be a singleton copy of \(h\). It would need at least \(12-t-1\ge9\) neighbors in \(H[S]\). But its \(H\)-degree is nine **before** excluding the absent copies of \(i,j\), both its neighbors. Hence \(t=0\).

A \(1+11\) shore split requires ten \(H\)-neighbors at the singleton. A \(3+9\) split requires a nonendpoint on the smaller shore to have nine \(H\)-neighbors across, including the opposite endpoint, **plus** that endpoint’s absent twin. Both exceed degree nine.

For the remaining \(5+7\) split, orient \(i\) on the smaller shore. Let \(A'\) and \(B'\) be the root sets of the four and six nonendpoints on the respective shores. Then
\[
|A'|\ge2,\quad |B'|\ge3,\quad A'\subseteq N_D(j),\quad B'\subseteq N_D(i).
\]
Their intersection is contained in \(\{h\}\), so choose \(r\in A'\setminus B'\). It must be adjacent in \(D\) to \(j\) and all of \(B'\). Quarticity forces \(|B'|=3\) and \(N_D(r)=\{j\}\cup B'\). The six vertices on the larger shore therefore exhaust both copies of every root in \(B'\). Consequently \(A'\cap B'=\varnothing\), and a second root \(s\in A'\) has the same four neighbors as \(r\).

Now count two-step walks from \(r\): its nonneighbor \(s\) receives four, its nonneighbor \(i\) receives at least three through \(B'\), and its six other nonneighbors need at least one each. That requires **at least 13 walks where only 12 exist**. This excludes every diameter-two quartic root on 13 vertices without generating them.

**3. The \((30,8)\) spread construction: no nonincident point–plane edge is indispensable.** The useful invariant is **codegree in \(H\)**. Two vertices of the same type have at most five common neighbors; a mixed pair has at most eight. To see the first bound for points, represent each point by the edge joining its two spread lines in the bipartite intersection graph of \(L_0,L_1\). This graph is simple and cubic. Two edges have at most two common neighbors in its line graph, and two points lie in just three common planes. The plane bound is dual. For a mixed pair, at most four common neighbors are points and at most four are planes.

Fix a nonincident point \(p\) and plane \(\pi\). Among their four common \(H\)-neighbors, the two points are nonadjacent in \(H\): they are on different selected lines through \(p\) and share neither spread line. Dually the two planes are nonadjacent. Thus a clique among the four has size at most two, giving \(t\le2\).

For \(t>0\), each additional odd component has size one or three, being contained in those four vertices. A triple would need all \(14-t-3\ge9\) outside vertices of \(S\setminus T\) as common \(H\)-neighbors, exceeding codegree eight. For \(t=1\), a singleton needs 12 neighbors, exceeding degree 11. For \(t=2\), two singletons need ten common neighbors, again exceeding eight.

Finally, for \(t=0\), a \(1+13\) split exceeds degree 11, and a \(3+11\) split needs 11 common neighbors for the two smaller-shore nonendpoints. In either a \(5+9\) or a \(7+7\) split, two smaller-shore nonendpoints have the same type and need at least seven common neighbors, exceeding five. This obstruction is independent of the chosen spread pair.
