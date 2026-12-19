REPORT:

**No counterexample in the 24 specified cases.** For every \(m\in\{5,6,7,8\}\), \(k\in\{2,3,5\}\), and both target partitions, the normalized coefficient is strictly positive at every degree in the interval below and zero outside it. Here \(n=m+10\), \(r_0=\lfloor n/2\rfloor\), and \(\mu_r=(2^r,1^{n-2r})\).

| \(m\) | Support for \(r=r_0\) | Support for \(r=r_0-1\) |
|---:|---|---|
| 5 | \([7k,\,20k+49]\) | \([7k,\,20k+51]\) |
| 6 | \([9k,\,25k+56]\) | \([9k,\,25k+57]\) |
| 7 | \([12k,\,31k+64]\) | \([12k,\,31k+66]\) |
| 8 | \([15k,\,38k+72]\) | \([15k,\,38k+73]\) |

I computed each \(R_j\) by enumerating the binary fillings of \(\lambda'\). For every target, the alternating sum \(U_r=\sum_{j=0}^r F_jR_j\) from (7.2) agreed exactly with inversion of the vertical-strip Pieri rule (6.5)–(6.6). I then divided \((t;t)_r(t;t)_{n-2r}U_r\) by \((1-t)^n\) in \(\mathbb Z[t]\). Every remainder was zero. Every quotient had highest-degree coefficient \(1\); its lowest-degree coefficient was \(2\) for \(m\in\{5,7\}\) and \(r=r_0\), and \(1\) otherwise.

The sandbox retained the histograms at `/tmp/two_column_R_b9qn8f6o.npz`; entry `[j,d]` of `m{m}_k{k}` is \([t^d]R_j\). The proposed search is exhausted for these parameters: the evidence supports Conjecture 1.5 here, without settling it in general.
