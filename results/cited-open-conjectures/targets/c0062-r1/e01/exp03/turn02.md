REPORT:
**None of the 12 tested coefficients is a counterexample to Conjecture 1.5.** Each normalized Hall–Littlewood \(P\)-coefficient \(A_i(t)\) has a positive integer coefficient at every exponent in the indicated interval and is zero outside it. Each has leading coefficient \(1\).

| \(\lambda\) | \(k\) | Support of \(A_2\) | Support of \(A_3\) | Support of \(A_4\) |
|---|---:|---:|---:|---:|
| \((6,4,3,2,1)\) | 2 | \(34\)–\(142\) | \(28\)–\(131\) | \(24\)–\(122\) |
| \((6,4,3,2,1)\) | 3 | \(51\)–\(167\) | \(42\)–\(156\) | \(36\)–\(147\) |
| \((8,6,4,2,1)\) | 2 | \(76\)–\(272\) | \(66\)–\(256\) | \(60\)–\(242\) |
| \((8,6,4,2,1)\) | 3 | \(114\)–\(322\) | \(99\)–\(306\) | \(90\)–\(292\) |

I computed \(G_d=[z^d]G(z)\) for \(0\le d\le4\) by enumerating the binary HHL fillings, and independently checked each \(G_d(8192)\) by exact Macdonald branching. The sign test used the **full polynomials**, not their values at \(8192\). With \(n=|\lambda|\), the triangular inversion was
\[
B_d=G_d-\sum_{j<d}{n-2j\brack d-j}_t B_j,\qquad
A_d=[d]_t![n-2d]_t!\,\frac{B_d}{(1-t)^d}.
\]
Every division was exact in \(\mathbb Z[t]\). At \(d=0\) this reproduced \(t^{25k}[16]_t!\) and \(t^{50k}[21]_t!\), respectively. Moving from \(i=2\) to \(i=4\) lowered both support endpoints in every row but introduced neither gaps nor negative coefficients. This rules out the proposed counterexamples, not counterexamples elsewhere.
