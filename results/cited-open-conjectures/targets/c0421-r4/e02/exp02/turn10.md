REPORT:

No counterexample was found. The fixed-window Frobenius hypothesis gives exact maxima, but the maximizing primes are already too large for those hits to cover all nonresidues. There is also a uniform obstruction: **for every odd prime, no window of three or four consecutive admissible ranks covers every quadratic nonresidue.** This rules out those windows as counterexample certificates. It does not rule out coverage by nonconsecutive ranks or by the full rank range.

For \(J=\{j,j+1,j+2\}\), I computed the maximum number \(T\) of distinct covered nonresidues in the good-reduction Frobenius classes. The table gives the least admissible good prime attaining it and an **all-rank survivor** at that prime. Here \(m=(p-1)/2\) and \(W=\prod_{r=0}^{m}Q_r(c)\bmod p\).

| \(j\) | Degree budget | Exact max \(T\) | Density of maximizing primes | Least such \(p\) | Survivor \((c,W)\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 4 | \(1/32\) | 211 | \((2,78)\) |
| 3 | 5 | 5 | \(1/64\) | 461 | \((3,85)\) |
| 4 | 7 | 7 | \(1/1536\) | 3,049 | \((11,919)\) |
| 5 | 8 | 8 | \(1/18432\) | 411,503 | \((5,340983)\) |
| 6 | 10 | 9 | \(1/147456\) | 2,868,617 | \((5,1178789)\) |
| 7 | 11 | 10 | \(1/589824\) | 45,925,151 | \((23,15580368)\) |

The two deficits have an exact explanation. The discriminant squareclasses of \(Q_7,Q_8\) are \(330,182\), while the product of the three roots of \(Q_7\) has squareclass \(15015\). Since \(330\cdot182=4\cdot15015\), splitting both polynomials forces that root product to be a square; all three roots of \(Q_7\) cannot be nonresidues. The table shows that losing just one hit is attainable. For every \(8\le j\le22\), the Frobenius maximum instead equals the degree budget.

The size mismatch is substantial: at \(p=45{,}925{,}151\), the maximizing window covers **10 of 22,962,575** nonresidues. To reproduce the survivor certificate, take \(c=23\); then \(c^m\equiv-1\pmod p\). Start with \(q_0=q_1=1\) and iterate
\[
q_r=r^{-1}\big((2r-1)b_rq_{r-1}-(r-1)q_{r-2}\big),\qquad
b_r=\begin{cases}c&r\text{ even},\\1&r\text{ odd}.\end{cases}
\]
The Legendre recurrence gives \(q_r=Q_r(c)\), and their product is \(15{,}580{,}368\not\equiv0\pmod p\). In the opposite regime, I checked all **435,924** prime-window pairs with \(2\le j\le2700\) and \(j+2\le m\le\sum_{r\in J}\lfloor r/2\rfloor\), including bad reduction. The largest fraction covered was \(3/6\), uniquely at \(p=13,\ J=\{4,5,6\}\).

**Certificate for the uniform four-rank obstruction.** Write the window as \(n-1,\ldots,n+2\), put \(a=m-(n+2)\), \(h=n(n+1)^2(n+2)\), and \(H=h\prod_{r=n-1}^{n+2}P_r(x)\). Full coverage would imply
\[
H=(1+x^{p-1})L,\qquad \deg L\le p-7-4a,\qquad L(1)=h/2\ne0.
\]
Indeed, the roots of \(1+x^{p-1}\) are exactly the two square roots of each nonresidue, and they are simple.

The differential certificate can be rebuilt as follows. Set \(\delta=(1-x^2)d/dx,\ y=P_n,\ v=\delta y\), so \(\delta v=-n(n+1)(1-x^2)y\). Express \(H\) as a quartic in \(y,v\) using \(nP_{n-1}=nxy+v\), \((n+1)P_{n+1}=(n+1)xy-v\), and the Legendre recurrence. Form the six coefficient rows of \(\delta^iH\), \(0\le i\le5\), in the basis \(y^{4-k}v^k\). Let \(A_i\) be \((-1)^i\) times the determinant after deleting row \(i\). Then \(D=\sum A_i\delta^i\) annihilates \(H\), with
\[
\deg A_i\le25-i,\qquad A_0(1)=\cdots=A_4(1)=0,\qquad
A_5(1)=-4\cdot12\cdot24^2h^5.
\]

Since \(\delta(x^p)=0\), full coverage gives \(D(L)=-x^pD(L/x)\). The left side has degree at most \(p+18-4a\); the right side has no term below degree \(p-6\). For \(a\ge7\) the supports are disjoint, so \(D(L-L/x)=0\). But \(L-L/x\) has a simple zero at \(1\), and \(D\) preserves a simple zero there for \(p>3\): its linear coefficient is multiplied by \((-2)^5A_5(1)\ne0\). This is a contradiction.

For the seven remaining offsets \(0\le a\le6\) and \(p>257\), the same identity forces coefficients **19 through 42** of \(D(H/x)\) to vanish: \(\deg D(L/x)\le18-4a\), and \(D((H-L)/x)\) starts in degree at least \(p-7\). I computed those coefficients over \(\mathbb Q\) at \(n=-5/2-a\), the required value modulo \(p\), for each parity of \(n\). To reproduce them, normalize each Legendre factor by its first nonzero coefficient at zero and expand through degree 48 using
\[
t_{k+2}=\frac{k(k+1)-r(r+1)}{(k+1)(k+2)}\,t_k.
\]
In **all 14 cases**, the numerator gcd after removing prime factors \(\le257\) was **1**, and no denominator had a prime factor \(>257\). Thus no larger prime can make all the required coefficients vanish. Direct recurrence checked all **3,034** admissible four-rank windows at \(p\le257\); the maximum there was \(4/6\), uniquely at \(p=13,\ J=\{3,4,5,6\}\). Every admissible triple extends to a quadruple except the \(p=5\) case, where it covers only \(1/2\).

The Frobenius construction therefore succeeds at maximizing a prescribed window, but the three- and four-consecutive-rank route to a counterexample is closed. The evidence favors Conjecture 1.7; it does not prove a common survivor across all ranks.
