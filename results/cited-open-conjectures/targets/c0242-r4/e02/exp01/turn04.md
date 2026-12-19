REPORT:

**No nonconstant profile with exactly five occupied weights has deficit at least four, in any dimension.** The same holds for five unoccupied weights by complementation. Together with the interpolation root count, this means a counterexample to Conjecture 1.1 needs **at least six occupied and six unoccupied weights**. The five-weight hypothesis is exhausted; the unrestricted conjecture remains open.

Through span \(W=200\), the exact search tested 2,125,425 odd-gap patterns up to reversal. Of these, 798,558 passed the ratio-order test, but only two admitted integer margins satisfying both endpoint equations. The nonconstant one was \(n=11\), support \(\{2,3,4,7,8\}\); it already fails with \(M_0=55\). The only full match was \(n=4\), support \(\{0,1,2,3,4\}\), common product \(24\), and \((M_0,\ldots,M_4)=(0,0,0,0,384)\). This is the constant-one profile, not a counterexample.

**Why larger spans are excluded.** Reflect so \(A\le B\), put \(T=W+B-A\), and let \(L=\max_i\min(s_i,T-s_i)\). An equal-product solution requires \(T<4L\). Otherwise the offsets lie in two end intervals of length \(L\). Reflecting if necessary, the left interval contains at least three offsets. Between its two largest offsets \(a<b\), the logarithmic derivative of \(\prod_{s\ne a,b}|x-s|\) is at least \(1/L-2/(T-2L)\ge0\). Thus \(D_b\ge D_a\), while the binomial coefficient strictly increases from \(a\) to \(b\), contradicting equal products.

At an offset \(h\) of depth \(L\), equality requires
\[
\frac{u}{v}:=\frac{\binom{A+T}{L}}{\binom{A+L}{L}}=\frac{D_0}{D_h}.
\]
After cancelling \(h\), each side of the latter fraction is a product of three distances at most \(T\). Also \(\gcd(u,v)\mid P_T=\operatorname{lcm}(1,\ldots,T)\): the two disjoint numerator blocks lie in \(T\) consecutive integers, so for each prime \(p\) at least one block misses the first power of \(p\) above \(T\), and each lower power contributes at most one to its binomial valuation. Hence \(v\le T^3P_T\).

For \(L\ge51\), this bound and \(P_T\le4^T\) give \((1+A/L)^L\le v\le512^L\), so \(A\le511L\). Comparing \((1+L/(A+L))^L\le u/v<(4L)^3\) then gives \(A\ge L\) and \(L<32768\). Consequently the \(L\) integers ending at \(A+T\) are all above \(T\) and must be prime-free: a prime there would survive in the reduced numerator of \(u/v\), but could not divide \(D_0/h\).

Sieving through \(515\cdot32767=16{,}875{,}005\) reduced the possible prime-free length to 153; sieving through \(515\cdot153=78{,}795\) reduced it to 71. For \(51\le L\le71\), exact inversion of \(\binom{A+L}{L}\le(4L)^4P_{4L}\) gave \(A+T\le2497\). The longest prime-free run there is only **33**, from 1328 through 1360. This excludes every \(L\ge51\), hence every \(W>200\).

An independent enumeration for \(2\le L\le50\) tested 1,124,248 margin triples. Only 105 survived the reduced-fraction tests, only two odd-gap supports matched the depth equation up to reflection, and only the constant profile matched all five products.
