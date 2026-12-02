REPORT:

**\((20,17)\) is not a counterexample: its girth is exactly \(24\).** From the all-zero edge, use the following coordinate-0 increments, alternating left and right, left first:
\[
h=(7,3,9,2,11,10,16,8,11,7,15,14),
\]
then append \(-h\) in the **same order**, modulo \(17\). Replaying (1) returned both endpoints to zero, gave 24 distinct side-labeled vertices, and gave zero for all \(24\cdot19=456\) cyclic incidence residuals. This certifies a 24-cycle; the paper’s lower bound gives equality.

The rational search tested 22 distinct \(t=a/b\) with \(0<|a|\le5,\ 1\le b\le3,\ |a|\ne b\), and all eight root assignments for each. Of 176 trials, **44 peeled completely**: exactly masks 3 and 4 for every \(t\), where a set bit chooses \(-1/t\) on the corresponding factor in the stated order. Each successful peeling dropped the leading degree by one at every step from 12 to 0, multiplied back to the input matrix, and passed the same 456-residual replay over \(\mathbb Q\).

Two halves at \(t=-3\) suffice to attain the full intersection of bad-prime sets:

| Mask | Rational half \(h\), followed by \(-h\) | Primes dividing an increment numerator or denominator |
|---|---|---|
| 3 | \(9/11,-121/90,-20/11,3/10,5/2,-4/3,-5/22,121/30,60/143,-169/90,-9/13,8/3\) | \(2,3,5,11,13\) |
| 4 | \(9/31,961/90,-60/527,-289/30,5/68,16/3,5/12,-27/10,-20/21,49/90,9/7,8/3\) | \(2,3,5,7,17,31\) |

The intersection is **\(\{2,3,5\}\)**. In every other characteristic, at least one word reduces with all increments nonzero, so closure and cyclic backtracklessness persist over the prime field and every extension. Mask 3 gives the displayed \(\mathbb F_{17}\) witness directly; no divisor census is needed. Together with the supplied log’s coverage of characteristics \(2,3,5\), this establishes \(g(D(20,q))=24\) for every prime power \(q\ge4\).
