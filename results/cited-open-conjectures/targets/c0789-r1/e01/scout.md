**None of the three proposed searches can produce a counterexample.** The first fails before signing, the second before choosing offsets, and the third before forming inverse bundles. These are exclusions of the proposed families, not a proof of Payne’s conjecture.

The classical literature I would use is Hussain’s chain construction for biplanes, Turyn’s self-conjugacy method for difference sets, and the fractional-linear action on a finite projective line. Lander’s *Symmetric Designs: An Algebraic Approach* (1983) and Dembowski’s *Finite Geometries* (1968) are background references; I am not attributing the specific exclusions below to them.

**1. At \(s=15\), one involution already rules out the proposed \(A_6\) action.** Take \(\tau=(12)(34)\). On the 16 pencil labels it fixes \(0,12,34,56\) and has six transpositions. Its fixed points in the biplane are therefore \(p\), the \(\binom42\) edges between fixed labels, and the six edges exchanged end-for-end: **13 fixed points**. There are also 13 fixed blocks, since the nonsingular incidence matrix intertwines the point and block permutations.

At any fixed point, let \(r\) be the number of fixed blocks through it. Counting fixed points from that pencil gives
\[
13=1+\binom r2+(16-r)/2,
\]
so \(r=4\). Dually, each fixed block contains four fixed points. In the incidence graph restricted to fixed objects, vertices at distance two have exactly two common neighbors: once one of the two common neighbors in the biplane is fixed, the other must be fixed too.

Every component of such a 4-regular bipartite graph has **7 or 8 points**. From a point there are six points at distance two, giving the lower bound. For the upper bound, a vertex at distance \(i\) has at least \(i\) neighbors at distance \(i-1\): induct along a shortest path, completing a square through each predecessor of the preceding vertex. The resulting neighbors are distinct because two vertices cannot have three common neighbors. Thus layer \(i\) has size at most \(\binom4i\), giving at most \(1+6+1=8\) points. Since 13 is not a sum of 7s and 8s, the quotient biplane with this action cannot exist. No symmetry assumption on the signing is involved.

**2. At \(s=17\), self-conjugacy rules out the relative difference set in the specified group.** Work in \(R=\mathbb F_9[X]/(X^7-1)\), with \(i^2=-1\), and send \(a\mapsto X,\ t\mapsto i\). This respects the group relation since \(43\equiv1\pmod7\). If \(F\) is the image of the sum of the elements of \(D\), the required histogram gives the group-ring identity
\[
DD^{(-1)}=18\cdot1+\sum_{g\in G}g-(1+z).
\]
Its right side maps to zero: the characteristic is three and \(z\mapsto-1\). On the left, inversion acts on the images of group elements by the 27th power, since \(27\equiv-1\pmod7\) and \(\pmod4\). Frobenius therefore gives \(F^{28}=0\). But \(X^7-1\) is square-free in characteristic three, so \(F=0\).

Write \(n_{j,r}\) for the number of marks in layer \(j\) congruent to \(r\bmod7\). The coefficient of \(X^r\) now gives
\[
n_{0,r}-n_{2,r}\equiv n_{1,r}-n_{3,r}\equiv0\pmod3.
\]
Both differences sum to \(3\) over \(r\) for the proposed layer sizes. Thus layer 0 has three marks in one residue class, and layer 1 also has three in one residue class. Those triples require **12 ordered internal differences in the 10 nonidentity elements of \(\langle a^7\rangle\)**. This contradicts the histogram, independently of span or offsets. In fact changing layer sizes cannot help: evaluation at \(a=1,t=i\) over \(\mathbb C\) forces \((|A_0|-|A_2|)^2+(|A_1|-|A_3|)^2=18\), so both differences have absolute value three.

**3. At \(s=17\), no one-swap fractional-linear seed passes its own translation-orbit test.** On finite inputs with finite output, put \(\delta_g(x)=g(x)-x\). A pair \(x,x+c\) with equal displacement gives an agreement of \(g\) with \(T_cgT_{-c}\). For \(c\ne0\) the inverse exception cannot apply: it would make \(T_{2c}\) centralize \(g\), impossible because \(g(\infty)\) is finite.

Write a nonaffine fractional-linear map as \(m(d+y)=u+b/y\), with \(b\ne0\). Distinct nonzero \(y,z\) have equal displacement exactly when \(yz=-b\). The involution \(y\mapsto-b/y\) on 16 symbols therefore supplies at least seven disjoint unordered pairs. Negating both entries preserves their unsigned difference. At most one pair is fixed by negation: it must be \(\{y,-y\}\) with \(y^2=b\). Consequently there are **at least three pairs of pairs** with repeated unsigned differences. Swapping two outputs spoils at most two original pairs, since they are disjoint. A repeated difference survives, giving at least two agreements with the corresponding translate.

An affine base map fixes \(\infty\), so an eligible swap must exchange its output there with one finite output. On the remaining 16 finite inputs the displacement is affine, hence either injective or constant. This gives respectively zero or 15 agreements with each nonzero translate, never one. Thus the proposed pool has no surviving bundle, let alone an 8-clique.
