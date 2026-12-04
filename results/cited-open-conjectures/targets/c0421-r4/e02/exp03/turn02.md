REPORT:

No counterexample was found. For all **521 primes \(p\equiv5\pmod6\) with \(p\le8192\)**, the terminal rank hit \(c=-3\), but the top three ranks never covered every nonresidue. The two preceding ranks together hit at most **five** nonresidues at any tested prime.

I computed \(h_r=\deg\gcd(X^m+1,Q_r)\) for \(r=m-2,m-1,m\), where \(m=(p-1)/2\). The roots of \(X^m+1\) are exactly the nonresidues, and the three hit sets are disjoint by the Legendre recurrence. Thus, if \(D=(\lfloor(m-2)/2\rfloor-h_{m-2})+(\lfloor(m-1)/2\rfloor-h_{m-1})\), the exact number missed is \(D-(h_m-2)\).

Each row shows the prime with the **smallest fraction missed** in its band. The last column gives an all-rank witness, with \(W=\prod_{r=0}^m Q_r(c)\bmod p\).

| Prime band | \(p\) | \((h_{m-2},h_{m-1},h_m)\) | \(D\) vs. \(h_m-2\) | Missed / \(m\) | \((c,W)\) |
|---|---:|---:|---:|---:|---:|
| \(5<p\le64\) | 17 | (0, 1, 2) | 5 vs. 0 | 5/8 | (7, 16) |
| \(64<p\le256\) | 83 | (1, 1, 4) | 37 vs. 2 | 35/41 | (5, 79) |
| \(256<p\le1024\) | 269 | (0, 1, 11) | 131 vs. 9 | 122/134 | (7, 178) |
| \(1024<p\le2048\) | 1091 | (0, 1, 25) | 542 vs. 23 | 519/545 | (6, 1003) |
| \(2048<p\le4096\) | 2141 | (0, 0, 39) | 1068 vs. 37 | 1031/1070 | (3, 905) |
| \(4096<p\le8192\) | 4259 | (3, 1, 52) | 2123 vs. 50 | 2073/2129 | (2, 1874) |

At \(p=5\) the trio lacks degree capacity and misses one of two nonresidues. Among the 520 capacity-feasible primes, even the best trio covered only \(3/8\), at \(p=17\). The proposed three-rank route looks unpromising: the forced terminal hit is real, but it does not come close to compensating for the preceding ranks’ shortfall. The nonzero products certify the conjecture at the listed primes; the three-rank misses alone do not rule out a cover using all ranks elsewhere.
