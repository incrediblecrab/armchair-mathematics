REPORT:
No quintic counterexample exists in either requested range: **\(q\le 10{,}000\) with no height cutoff**, or **\(c\le 10^{25}\) with no denominator cutoff**. Both exclusions use the original definition’s exact test \(M^2>P^3\), with \(M=\min(p^5,kq^5)\) and \(P=|p^5-kq^5|pkq\).

**Denominator coverage.** For \(2\le k\le5000\), exact continued fractions gave 30,419 eligible convergents with \(q\le10{,}000\); none won. For every \(k\ge5001\), the sieve used the necessary bounds \(D^{15}5000^3 5001^5<q^{20}\) and \(p^2<q^3\). The first bound gave \(2D<q\) throughout, so each unit \(r=p\bmod q\) determined at most one signed defect. The lift retained all solutions, including when \(5\mid q\).

| Denominators | Largest allowed \(D\) | Bounded lifts tested | Passed \(q^5\mid p^5-d\) | Recovered \(k\ge5001\) |
|---|---:|---:|---:|---:|
| \(2\)–\(3000\) | 460 | 21,579 | 5,029 | 0 |
| \(3001\)–\(10{,}000\) | 2,293 | 152,587 | 17,436 | 0 |

For \(q=1\), \(M\le k\le P\), so \(M^2/P^3\le1/k<1\).

**Height coverage.** For \(q>10{,}000\), the inequality \(kq^5\le c\le10^{25}\) forces \(k<100{,}000\). Exact continued fractions for every irrational fifth root in that radicand range gave 11,737 eligible convergents with \(q>10{,}000\) and \(c\le10^{25}\): 2,437 for \(k\le5000\) and 9,300 for larger \(k\). None won.

The strongest directly scored example remained \(23^5-109\cdot9^5=2\), with \(M=6{,}436{,}341\), \(P=45{,}126\), and \(M^2/P^3=4{,}782{,}969/10{,}609{,}624<1\). The finite hypothesis is confirmed; any quintic witness to the requested test must exceed **both** cutoffs. The unrestricted conjecture remains open.
