REPORT:

No counterexample exists in either proposed family for any odd \(8193\le n\le65535\), with no gap restriction on the three radii. The prime bound rules out 10,346 of the 28,672 odd sizes; the exact sweep covered the remaining 18,326.

| Family | Pairs \((a,b)\) with \(w_b>w_a\) | Admissible square hits for \(c^2\) | Hits with required signs | Exact four-moment zeros |
|---|---:|---:|---:|---:|
| Three reflected pairs of ones | 209,935,548 | 309 | 90 | 0 |
| Three switches on the folded half | 206,705,889 | 321 | 48 | 0 |

The sieve used the necessary identity \((w_b-w_a)(c^2-b^2)=(b^2-a^2)w_a\) modulo \(P=2^{61}-1\). No tested denominator vanished. Since \(c^2\le N^2<P\), a genuine radius had to appear as an ordinary integer square of the correct parity in the residue range.

All 630 square hits were reconstructed as binary profiles, including those with incompatible signs. On the **original row \(n\)**, every one had \(M_0=M_2=0\) but **both \(M_1\ne0\) and \(M_3\ne0\)** over the integers. Thus every sieve hit had deficit exactly one. This hypothesis is exhausted on the stated interval; the result supports the conjecture there for these two families, not for arbitrary profiles.
