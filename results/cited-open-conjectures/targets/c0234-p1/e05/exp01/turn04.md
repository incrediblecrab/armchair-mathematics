REPORT:

**No counterexample: \(g(D(17,q))=g(D(18,q))=22\) for every prime power \(q\ge4\).** The nonsingular repeated-root construction succeeds over every such field except \(\mathbb F_7,\mathbb F_8,\mathbb F_9\). Unrestricted words give 22-cycles in all three exceptions. This settles the conjecture at \(k=17,18\), not in general.

**Unrestricted \(\mathbb F_7\) certificate.** I tested all \(6\cdot7^4=14{,}406\) quintics \(A\) with \(A(0)=1\) against all \(7^4=2{,}401\) monic quartics \(c\). For each pair I reduced \(H=Yc(Y^5-c)\) modulo \(A\); a nonzero constant remainder \(r\) gives the unique \(g=-1/r\). This found **9,249 factorizations, of which 3,102 peeled into legal words**. The test did not discard repeated factors or assume simple roots. None of the 9,249 solutions was singular at a repeated factor.

One successful triple was
\[
 A=1+Y^4+Y^5,\qquad c=6+5Y+Y^2+4Y^3+Y^4,\qquad g=5.
\]
It gave \((1+gH)/A=1+2Y+Y^2+4Y^3+3Y^4+5Y^5\) and the first word below.

| Field | First 11 increments | Last 11 increments |
|---|---|---|
| \(\mathbb F_7\) | `12362251325` | `33226315231` |
| \(\mathbb F_8\) | `63532514111` | `11416335363` |
| \(\mathbb F_9\) | `56144665733` | `65732582374` |

For \(\mathbb F_8\), digits are binary polynomial coefficients modulo \(\alpha^3+\alpha+1\); for \(\mathbb F_9\), digit \(a+3b\) denotes \(a+b\alpha\), with \(\alpha^2=-1\). I replayed each row directly from (1): start at the zero edge, alternately increment \(l_0,r_0\), hold the opposite endpoint fixed, and solve in increasing coordinate order, setting \(l_1=l_2\) as soon as \(l_2\) is computed. **In both dimensions every row returned both endpoints to zero and visited 22 distinct part-labelled vertices.** The paper’s lower bound is 22 in both dimensions.

**Why the other fields are covered.** With \(A=(1-Y)^5\), write \(z=Y-1\) and start with \(c=1\). For \(j=1,\ldots,4\), add \(z^j[z^j]F/(b+2)\) to the current \(c\), where \(F=1+Yc(bY^5-(b+1)c)\) is evaluated before the update. The two rational parameters **\(b=1,3\)** both gave exact divisions \(D=F/A\), peeled into 11 nonzero shears, and passed the 22-step replay in both dimensions. For each parameter I took the LCM of \(|\operatorname{num}(x)|\operatorname{den}(x)\) over the 22 increments and \(x=b,b+1,b+2\). The two LCMs have gcd **\(1176=2^3\cdot3\cdot7^2\)**. Thus in every other characteristic at least one rational word reduces with all increments defined and nonzero.

For the three remaining characteristics, I peeled over \(\mathbb F_p(b)\) and factored the numerators and denominators that must stay nonzero. The distinct excluded irreducibles had the following degrees and counts:

| \(p\) | Degree : number of excluded irreducibles | Exact admissible parameter counts in small fields |
|---|---|---|
| 2 | \(1:2,\ 3:2,\ 5:2,\ 10:2\) | \(q=4:2,\ 8:0,\ 16:14,\ 32:20\) |
| 3 | \(1:3,\ 2:3,\ 3:6,\ 5:2,\ 7:2\) | \(q=9:0,\ 27:6\) |
| 7 | \(1:7,\ 2:4,\ 4:2,\ 7:2,\ 8:2\) | \(q=7:0,\ 49:34\) |

An excluded degree-\(d\) factor removes exactly \(d\) parameters from \(\mathbb F_{p^e}\) if \(d\mid e\), and none otherwise. The total excluded degrees are respectively \(38,51,53\), so every larger field than the ones checked in its row has an admissible parameter. The three zero counts are therefore failures of the **restricted construction**, not of the conjecture.
