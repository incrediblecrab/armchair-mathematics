REPORT:

**No counterexample. For every admissible parameter in all three nine-point patterns, the exact maximum is 512 families’ members**, giving density \(512/2^n=2^{-|B|}\). This holds for all \(m\), not just the starting orders. The principal family \(\{S:B\subseteq S\}\) attains 512. These patterns therefore cannot disprove the conjecture; the general case remains open.

| Pattern | Largest seed pool | Largest pool at \(n\ge20\) | Largest pool overall | Oversized anchor orbits checked |
|---|---:|---:|---:|---:|
| \(4+3+2\) | 131 in both phases | 279 | 782 | 36 |
| \(3+2+2+2\) | 251 | 286 | 788 | 152 |
| \(3+3+2+1\) | 153 | 364 | 648 | 216 |

The pool counts are for anchors of minimum witness-mask size at least three. **All 404 oversized anchor orbits occurred at \(n=12\); none survived conflict matching.** The largest illustrates the distinction: for \(3+2+2+2\) at \((m,a,b)=(4,2,11)\), one has \(D=\{0,\ldots,8\}\) and \(X=W(X)=\{0,4,8\}\). Its pool contains 788 distinct holes. Sorting masks by cardinality and then by integer bitmask, and greedily pairing unused holes from disjoint masks, gives 341 disjoint conflicts. A compatible family containing that minimum-mask anchor thus has at most \(788-341=447\) members. The two \(4+3+2\) seed phases were checked separately; \(x\mapsto9x+16\bmod32\) carries the \(e=0\) seed to the \(e=3m\) seed.

**Upper-bound certificate.** For a nonempty anchor \(X\) minimizing \(k=|W(X)|\), every family hole \(Y\) has \(|W(Y)|\ge k\) and \(W(Y)\cap W(X)\ne\varnothing\). The census counted each such hole once, retaining its full mask. For \(k=1\) all holes lie in one block. For \(k=2\), write the witness blocks as \(A,A'\) and \(C=A\cap A'\). Pair each \(A\)-exclusive hole \(U\cup V\), with \(U\subseteq C\), with \((C\setminus U)\cup f(V)\), where \(f:A\setminus C\to A'\setminus C\) is a bijection. Their union contains \(X\) but fits neither witness. Counting common holes and at most one per pair gives 512. For \(k\ge3\), pool counts and the matchings above suffice without a clique solver.

**Why the census covers all \(m\).** Through \(m=36\), it tested 240,380 parameter tuples with distinct occupied fibers. After translating an anchor point to zero, candidate coordinates are \(d_i-d_j\) and witnesses for nonempty holes are \(d_i-d_j-d_\ell\). Their coincidences, and hence mask weights and conflicts, are determined by labeled triple-sum equalities. For \(m\ge28\), the fiber-center collision equations yield 43 possible rank-zero/one types for four-point fibers and \(1+186+5{,}958=6{,}145\) rank-zero/one/two types for three-point fibers, retaining carries modulo the fiber size. Higher rank forces \(m\) to divide a nonzero determinant of absolute value at most 9 or 27, respectively. In rank two, the unscaled projected minor \(q\le9\) transfers the same equations and carries to an \(m'\equiv m\pmod q\) in \([28,36]\). Every enumerated type was realized in that checked interval.
