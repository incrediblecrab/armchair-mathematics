I don’t know a certified counterexample. **The weight-parity search cannot find one at an odd prime length:** every initial segment has signed count \(S=N\bmod 2\). This rules out hypothesis 3 as a search strategy, but it does not prove adjacency: opposite-parity necklaces can still have minimum rotational Hamming distance at least three. The parity result below is a deduction from the classical tent-map construction, not a theorem I recall being stated for this necklace order.

**Hypothesis 3 — tent-map itineraries and a crossing count.** The relevant literature is the parity-lexicographic itinerary order of unimodal dynamics, as in Milnor–Thurston kneading theory. Take \(F(z)=1-|2z-1|\) on \([0,1]\). The point with periodic itinerary \(x^\infty\) has binary expansion \(0.\pi(x^\infty)\): the right branch reverses order, so each 1 flips the subsequent binary digits. Applying \(F\) rotates the itinerary. Thus, for prime length \(p\) and a rank cut \(T\), a necklace is in the tail exactly when its entire orbit stays at or above \(c=T/2^p\).

For \(0<c<2/3\), put \(H(z)=\max(c,F(z))\) on \([c,1]\), extending it constantly on either side. Since \(c\) is dyadic, its \(F\)-orbit eventually hits zero. Its first visit strictly below \(c\) therefore closes an \(H\)-cycle through \(c\), of length \(d>1\) since \(F(c)>c\). Every periodic orbit affected by clipping must contain \(c\). Consequently the fixed points of \(H^p\) are precisely the surviving fixed points of \(F^p\), plus the \(p\) clipped-cycle points if \(d=p\).

Now count crossings of \(H^p(z)-z\). It starts positive and ends negative, so there is one more downward crossing than upward. At a surviving word the slope of \(H^p\) is \((-1)^{|x|}2^p\), where \(|x|\) is its weight. At each clipped-cycle point \(H^p\) is locally constant when \(d=p\), because the clipping is strict. Hence the even-minus-odd count of surviving **points** is \(p\mathbf1_{d=p}-1\). The sole surviving constant is \(1^p\), contributing \(-1\); each other necklace contributes \(p\) points. The signed **necklace** count below the cut is therefore \(1-\mathbf1_{d=p}\), since the full signed count is zero by complementation. For \(c>2/3\) no orbit survives, so the count below is zero. In either case \(S\in\{0,1\}\), which forces \(S=N\bmod 2\).

For the proposed 10-bit cuts this gives an exact prediction at **all three primes**: \(S=1\) for \(1\le q\le682\), and \(S=0\) for \(683\le q<1024\). In the first range \(d\le11\), since a dyadic with denominator \(1024\) reaches zero within eleven tent-map steps.

**Hypothesis 1 — Fredricksen–Kessler–Maiorana necklace generation.** Use the classical generator on the half-words, then maximize over rotations using the actual Gray rank; the generator’s ordinary lexicographic representative is not the required maximum. The lift \(L\) preserves the **graph-distance test** as well as displayed Hamming distance:
\[
\min_j d_H(L(b),\rho^jL(c))=\min_i d_H(b,\rho^i c).
\]
Even shifts give exactly the half-word distances. Odd shifts put the two zero sets on disjoint parities and give distance \(|b|+|c|\), never smaller. The predecessor exception is also testable before lifting: if \(b\ne0^m\) has primitive root \(u\), then \(L(b)\) has primitive root \(L(u)\), since no odd shift preserves its nonempty zero set. Its root weight is \(2|u|_{\rm len}-\mathrm{wt}(u)\), of the same parity as \(\mathrm{wt}(u)\).

**Hypothesis 2 — Knuth–Morris–Pratt borders and parity-lex order.** The failure links enumerate all tied suffix-prefix borders. For the two specified borders there is a concrete filter: writing \(s\) for the 12-bit completion, minimality requires
\[
\operatorname{rk}_{12}(VU W_1)\ \le\ \operatorname{rk}_{12}(s)\
\le\ \operatorname{rk}_{12}(W U_1U_2U_3U_4U_5).
\]
After the common \(U\), its even weight preserves comparison; after the common \(UVU\), its odd weight reverses it. These bounds identify candidate cylinder edges without assuming those two rotations are decisive. Equality requires continuing the comparison, and every other rotation still has to be checked before claiming a witness.
