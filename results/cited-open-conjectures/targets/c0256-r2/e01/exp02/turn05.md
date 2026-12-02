REPORT:

No counterexample exists among the dyadic-block/mod-24 masks with \(B=1,2,4,8\). For every tested block count and **every** power-of-two block length \(H\ge256\), the exact maximum is \(5BH/8\).

For \(B=1,2,4\), the carry-hypergraph search ruled out selecting more than \(15B\) cells. It also ruled out exceeding \(5BH/8\) at \(H=256\) and \(512\), the smallest lengths with remainders \(16\) and \(8\) modulo \(24\). These checks cover all larger lengths: at fixed remainder, increasing \(\lfloor H/24\rfloor\) by one changes the surplus over \(5BH/8\) by \(k-15B\) for a \(k\)-cell mask.

For \(B=8\), at least 65 odd cells guarantee enough odd residues for Proposition 2 to apply. Otherwise, the exact even-cell cap was 56; at exactly 64 odd cells, the doubling-pair saturation check tightened it to 52. Thus this remaining case has at most \(\max(63+56,64+52)=119\) cells, and both base-length weighted searches ruled out even equality.

The bound is attained by selecting \(x\bmod 8\in\{1,3,4,5,7\}\) in every block. Direct enumeration found **zero cubes among all \(5^3=125\) ordered generator triples** modulo 8, including repetitions, so its pullback is cube-free and has exactly \(5BH/8\) elements. The mask hypothesis is exhausted for these four block counts; the unrestricted conjecture remains open.
