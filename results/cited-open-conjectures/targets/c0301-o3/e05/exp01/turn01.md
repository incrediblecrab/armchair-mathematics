REPORT:

**No rank-two profile can give a counterexample in its first period.** For every \((a,b,c)\), with \(k=a+b+c\) and \(M=2k+4\), the admissible-array series \(F\) and the displayed product \(P\) agree in every degree \(0\le d\le M\).

The two extremes illustrate why counting omitted arrays alone gives a misleading signal. Each pair below lists the coefficients at degrees \(M-1,M\), in that order. \(F_1\) imposes only the first positive-column path inequality.

| Profile | \(M\) | \(F_1\) | Arrays removed | \(F=P\) at these degrees |
|---|---:|---:|---:|---:|
| \((0,2,0)\) | 8 | \((16,26)\) | \((3,4)\) | \((13,22)\) |
| \((1,0,1)\) | 8 | \((6,14)\) | \((1,2)\) | \((5,12)\) |
| \((0,4,0)\) | 12 | \((110,165)\) | \((5,6)\) | \((105,159)\) |
| \((2,0,2)\) | 12 | \((35,66)\) | \((1,2)\) | \((34,64)\) |

**Exact calculation.** Let \(U=1/((q;q)_\infty(q^2;q^2)_\infty)\). The size-one frequency \(w\) and size-two frequencies \(x,y\) obey \(w+(x-a)_++(y-c)_+\le b\). Marking the used allowance by \(z\) and summing the three frequencies gives
\[
\frac{F_1}{U}=(1-q)[z^b]\frac{H_a(z)H_c(z)}
 {(1-z)(1-qz)(1-q^2z)^2},
\qquad H_d(z)=1-q^{2d+2}+(q^{2d+2}-q^2)z.
\]
Put \(X=b+1,\ Y=b+2a+2,\ Z=b+2c+2\). Extracting the coefficient gives
\[
\frac{F_1}{U}=K+q^{M-1}\big((b+1)(1-q^2)+q\big),\qquad
K=(1-q^X)(1-q^Y-q^Z)-q^{M-X}.
\]
Independently, \(P/U\equiv K\pmod{q^{M+1}}\): each theta factor paired with one \((q^M;q^M)_\infty\) contributes \(1-q^r-q^{M-r}\) through degree \(M\), and \(Y,Z>X\).

For \(k>0\), only a path centered at size three can cause an omitted violation through \(M\): a path centered at size five or later needs weight at least \(4(k+1)>M\). The first inequality permits at most \(k\) twos. Thus the first loss consists of \(k\) twos and one three, at \(M-1\). The two-colour split is \((x,k-x)\) with \(a\le x\le k-c\), giving exactly \(b+1\) arrays. None can acquire a one, since the twos already saturate the first inequality.

At \(M\), two threes and \(k-1\) twos allow \(b+[a>0]+[c>0]\) splits: the first colour count lies in \([a-1,k-c]\cap[0,k-1]\). The only other possibility is one four opposite \(k\) twos, giving \([a=0]+[c=0]\) arrays. The total is \(b+2\). For \(k=0\), the same losses \(1,2\) are the singleton three and the two colours of singleton four.

Since \(U^{-1}=1-q+O(q^2)\), the raw losses \((b+1,b+2)\) become normalized losses \((b+1,1)\), exactly the surplus of \(F_1/U\) over \(P/U\). Thus even the growing loss \(2t+1\) for \((0,2t,0)\) cancels for every \(t\). **The first-period counterexample search is ruled out; this does not establish the identity beyond that period or settle Primc’s periodicity conjecture.**
