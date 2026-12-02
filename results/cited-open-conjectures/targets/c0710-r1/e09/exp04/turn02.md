REPORT:

**No counterexample at \(N=57\).** The benchmark \(1+24i\) has exactly 12 square terms, at indices \(0,1,2,5,7,12,15,22,26,35,40,51\). The divisor scan and the logged large-divisor exclusion rule out 13 hits for every proposed step \(q=Mp^e\), where \(M=802241960520\) and \(p>31\), and for the separate eight-prime step. Unrestricted \(Q(57)\) remains open.

| Steps scanned | Short root pairs | 2-hit windows | 3-hit windows | Windows with ≥4 hits |
|---|---:|---:|---:|---:|
| \(Mp\), all 80 primes \(37\le p\le467\) | 983,040 | 53,315,288 | 14,632 | 0 |
| \(M\) alone | 6,144 | 332,074 | 1,238 | 0 |
| \(120\cdot101\cdot103\cdot107\cdot109\cdot113\cdot127\cdot131\cdot137\) | 6,144 | 333,312 | 0 | 0 |

Windows are counted once per marked pair at index distance \(h\le4\). **Every 13-hit window must occur in this count:** otherwise its twelve successive gaps span at least \(12\cdot5=60>56\). For each \(h=1,2,3,4\), factoring \(hq/4=uv\) with \(u\le v\) enumerated every possible pair of roots \(v-u,v+u\). Exact integer square tests then counted the hits in every containing window. The table makes no claim about windows without a short pair.

The exponent cutoff is exact. For \(P=p^e\ge470\), \(D=41354P\) has \(R(D)=16\) and \(D^2\ge MP\), so the logged exclusion applies to primitive steps. This survives removal of a common square factor: the remaining step is \(MP'/s^2\), with \(s\in\{1,2\}\) and \(P'\) a power of \(p\) or 1. For \(P'\ge470\), \(41354P'\) still divides that step and its square still dominates it. Below 470, \(P'\) is 1 or a scanned prime, and multiplying back by \(s^2\) preserves every square hit. Finally, a nontrivial squarefree compression factor in the paper’s normalization cannot hide a win: an odd factor leaves at most 19 terms, with at most \(2Q(12)=10\) hits; an even factor leaves an odd step, with at most 12 hits by the square residues modulo 64.
