REPORT:

**No counterexample occurs in the 36 specified cases.** For every \(h=5,6,7,8\), \(b=2,3,4\), and \(k=2,3,7\), the normalized Hall–Littlewood coefficient was strictly positive at every degree between its support endpoints. Across the 36 polynomials, there were **11,535 positive coefficients, no negative coefficients, and no internal zeros**.

Writing \(N=n(\lambda')=\binom{h+1}{3}\), I enumerated all binary HHL fillings with \(j\le b\) twos. With \(f_j\) from (7.2) and \(S\) the set of boxes filled with twos, the polynomial scanned was
\[
[b]_t![n-2b]_t!\,
\frac{\displaystyle\sum_{j=0}^{b} f_j(t)
 \sum_{|S|=j}t^{k(N-\operatorname{inv}(S))+\operatorname{maj}(S)}}
 {(1-t)^b}.
\]
Every division was exact in \(\mathbb Z[t]\). **Even before multiplication by the two \(t\)-factorials, all 36 quotients had no negative coefficients.** All 12 single-column controls recovered \(t^{kN}[n]_t!\).

On this grid, the observed support endpoints were
\[
d_{\min}=k\bigl(N-b(h-3)-3\bigr),\qquad
d_{\max}=kN+\binom{n-b}{2}+\binom b2.
\]
The coefficient at \(d_{\min}\) was \(2\) for \(b=3\) and \(1\) otherwise; the coefficient at \(d_{\max}\) was always \(1\). For example, at \((h,b,k)=(8,4,7)\), the support was exactly \(427\) through \(1090\), beginning with \(1,34,593,7070,64786\).

The proposed grid is therefore ruled out as a source of counterexamples. Its results support Conjecture 1.5 but do not settle it beyond these cases.
