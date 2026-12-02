REPORT:

**No parity violation occurred at any of the 3,069 tested cuts.** For each \(p\in\{59,73,97\}\), counting all necklaces with minimum BRGC rank strictly below \(q\,2^{p-10}\), constants included, gave
\[
S=N\bmod 2=
\begin{cases}
1,&1\le q\le 682,\\
0,&683\le q\le 1023.
\end{cases}
\]

The counts came from exact unsigned and signed closed-walk traces with the prime-length Burnside correction. As an independent control, direct BRGC enumeration at \(p=11\) matched both counts at all 1,023 cuts. At \(p=97\), for example, \(N=1633570361118852321516370111\) at \(q=682\); it increases by exactly one at \(q=683\), when \(1^{97}\) enters the initial segment.

**The 10-bit parity-cut strategy is exhausted for these primes.** It yields no candidate counterexample and does not establish adjacency: opposite-parity necklaces can still have minimum rotational Hamming distance at least three.
