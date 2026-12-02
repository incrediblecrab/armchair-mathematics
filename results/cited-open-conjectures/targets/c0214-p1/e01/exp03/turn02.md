REPORT:
**No counterexample occurs for \(4\le r\le32\).** Across the 29 capped shapes, all 1,740 nonconstant monomial coefficients are strictly positive. Every constant coefficient is zero.

The cap reduces the linear coefficient but never reverses its sign. For every tested \(r\), the exact value matches
\[
[t]\Omega_r(t)=\frac{4}{(2r+5)\binom{2r+4}{r+2}}.
\]
It decreases strictly from \(1/3003\) at \(r=4\) to \(1/490814965447899948765\) at \(r=32\). The formula describes the tested range; it is not asserted here for larger \(r\).

I counted weak fillings with labels \(1,\ldots,t\), which gives the paper’s shifted argument \(t-1\). For each \(r\), I recovered the degree-\(n\) polynomial, \(n=3r+6\), from its counts at \(t=0,\ldots,n\) by exact forward differences and checked it at \(n+1\). The uncapped transfer recovered \((r+1)!(r-1)!/(2r+1)!\) in every case. Direct enumeration using the shifted column coordinates independently matched the capped counts at \(t=1,2,3\) for every \(r\).

For a reproducible example, \(r=4\) gives \(\lambda=(11,9,7,5,3,2,1)\), \(\mu=(8,6,4,2)\). Its count vector at \(t=0,\ldots,18\) is:
```text
0, 1, 568, 60760, 2461400, 52785516, 722544592, 7082739456,
53634503160, 330697511925, 1724466056632, 7823792072200,
31560204319280, 115132357495120, 385010380507200, 1193252151418880,
3458551994442672, 9445333213697841, 24459121144525080
```

The proposed sign reversal is ruled out on the specified range. These results support, but do not prove, the general conjecture.
