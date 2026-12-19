REPORT:

No counterexample. For every \(m\ge13\), no normalized step \(q\) with at most eight distinct prime factors admits \(m\) square hits of index span \(W<b_m\), **without any cutoff on \(q\)**. In particular, \(Q(52;24,1)=12\), so any strict win at any \(N\ge52\) requires a normalized step with at least nine distinct prime factors. This rules out the tested family, not a counterexample with more prime factors.

For \(q>10^6\), the exact reconstruction counts were:

| Distinct primes | Odd \((q,\text{residue})\) seeds | Even \((q,\text{residue})\) seeds | Strict wins |
|---:|---:|---:|---:|
| 1–4 | 0 | 0 | 0 |
| 5 | 0 | 31 | 0 |
| 6 | 1 | 33,355 | 0 |
| 7 | 2 | 212,540 | 0 |
| 8 | 0 | 765,705 | 0 |

The bin count forced a repeated split except at \(s=8,\ m=13,14,15,16\). There the maximum index spans were \(56,69,76,91\), all below \(256\), and the 13-label code obstruction forced a repeated split as well. Divisor enumeration, including the cases \(A=0\) or \(D=0\), therefore covered every possible large-step winner. The full-period check covered **100,429 moduli, 1,011,634 residue seeds and 48,391,495,168 consecutive-root windows**, including period crossings. A separate exact scan for \(q\le10^6\) also found no strict win for \(m\ge13\), with \(q=1,24\) handled directly.

The smallest \(W-b_m\) among the reconstructed large-step seeds was **\(+1,487\)**, not a win. At \(q=2,042,040,\ a=220,492,801=14,849^2\), the 13 hit indices through the thirteenth square were
\[
0,18,97,206,436,483,660,841,893,1002,1279,1477,1544.
\]
Thus \(W=1544\) against \(b_{13}=57\). Directly at \(N=57\), this progression has **2** squares versus the benchmark’s **12**.
