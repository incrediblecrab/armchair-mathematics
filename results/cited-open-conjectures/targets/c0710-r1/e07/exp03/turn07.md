REPORT:
No counterexample. For every nonzero step \(q\) whose prime divisors lie in \(S=\{2,3,5,7,11,13\}\), with **no exponent cutoff**, the exact maximum is 12 squares at \(N=57\) and 13 at \(N=70\). Both equal the \(1+24n\) benchmark.

| \(N\) | Short-triple span tested | Anchored windows tested | Hits needed to win | Maximum found |
|---:|---:|---:|---:|---:|
| 57 | \(K\le9\) | 240,800 | 13 | 12 |
| 70 | \(K\le11\) | 452,319 | 14 | 13 |

The enumeration found **545** unordered coprime positive \(S\)-unit triples \(u+v=w\), the largest being \(91+1{,}771{,}470=1{,}771{,}561\). Starting from the Győry–Yu height bound, exact modular-lattice reductions gave exponent bounds \((63,39,27,22,18,17)\) in prime order. Exhausting that box took 32,833,435 candidate pairs. Each window was tested by clearing denominators by a common square and applying integer square roots.

A separate scan through \(K\le11\) classified **ties** in the tested step family, up to reversal and common square scaling. At \(N=57\), only \(q=24,\ a=1+24t\) for \(-5\le t\le1\) tied. At \(N=70\), the corresponding range was \(-12\le t\le1\), with one additional tie: \(a=1,\ q=120\). Its square indices are exactly \(0,1,3,7,8,14,20,29,31,42,52,66,69\): **13, not 14**.

The prime-support search is exhausted, but the unrestricted conjecture remains open. Short span alone does **not** force \(S\)-smooth reduced gaps: \(1+28560n\) has roots \(1,169,239\) at indices \(0,1,2\), giving \((u,w-u,w)=(12,5,17)\). Any win at either tested length must have such an outside prime in **every** triple within the indicated span.
