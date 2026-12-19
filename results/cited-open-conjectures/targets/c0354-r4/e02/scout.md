I don’t know a pre-paper counterexample. **Kleitman’s cube diameter theorem** gives an exact benchmark for all three searches. Write \(B(m,r)=\sum_{k=0}^r\binom mk\). The maximum **cardinality** of a product is
\[
M(n,p,q)=
\max_{\substack{i,j\ge0\\p+2i+q+2j\le n}}
2^{\,n-p-2i-q-2j}B(p+2i,i)B(q+2j,j).
\]
Indeed, a \(p\)-intersecting factor on \(m\) coordinates has Hamming diameter at most \(m-p\). Kleitman’s bound is attained by allowing at most \(i\) zeros on \(p+2i\) coordinates, with one free coordinate in the odd-diameter case. Complementation gives the other factor. This is an upper bound on products, **not** on arbitrary \((p,q)\)-families.

1. **\((39,3,6)\): Hilton–Milner exchanges and weighted Hall.** The classical Hilton–Milner construction keeps an exceptional set outside a star and deletes precisely the star members disjoint from it. For several outsiders, max-flow/min-cut captures the shared deletion cost exactly. For a pool \(C\), give \(s\to u\) capacity \(w(u)\), each outsider-to-conflicting-old-type arc infinite capacity, and each old-type-to-sink arc its weight. Then \(w(C)-\mathrm{mincut}=\max_{U\subseteq C}[w(U)-w(N(U))]\). A saturating flow excludes a gain from **every** subpool, even if \(C\) has internal conflicts. A deficient cut identifies the actual outsiders to inspect; it certifies a gain only if they are internally compatible.

2. **\((43,2,6)\): shifting and Frankl’s prefix families.** The classical thresholds \(\{F:2|F\cap[\ell]|-\ell\ge p\}\) are the individual passing tests in the proposal. The shifted-family lattice-path argument suggests a stronger test: two members need only satisfy
   \[
   |F\cap[\ell]|+|G\cap[\ell]|\ge \ell+p
   \]
   at some prefix. One member can fall short of its quota if the other supplies the difference. With *all* prefixes available this condition is also necessary for a left-shifted \(p\)-intersecting family: otherwise \(G\) can be shifted into \(F^c\) together with the first \(p-1\) elements of \(F\). The reversed statement applies to common zeros on suffixes. Thus, if the Boolean-mask search stalls, retain the **counts** at the same five cuts before adding more lengths.

3. **\((34,3,3)\): Hamming anticodes and distance functions.** For \(L_t=\{c:h(c)\ge t\}\), oddness and the edge bound give \(d(c,\overline{c'})\ge2t\) for \(c,c'\in L_t\). Hence \(L_t\) has diameter at most \(6-2t\), and Kleitman gives \(|L_1|\le22,\ |L_2|\le7,\ |L_3|\le1\). In fact, if \(h(c)=3\), the endpoint values \(3,-3\) force \(h(z)=3-d(z,c)\) everywhere. **Every genuinely nonlinear table therefore uses only heights \(-2,\ldots,2\).** An explicit cyclic seed is \(h(z)=(d(z,\bar A)-d(z,A))/2\), where \(A\) is the rotation orbit of `000011` and \(\bar A\) its bitwise-complement orbit. The distances have the same parity, so this is integer-valued, odd under complement, and 1-Lipschitz. It distinguishes adjacent from nonadjacent pairs of ones at the same rank.

These are search tools and class-specific bounds; none supplies a family with certified size above \(M\).
