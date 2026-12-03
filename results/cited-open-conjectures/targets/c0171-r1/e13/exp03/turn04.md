REPORT:
No counterexample. Across all **340,992 parameter tuples** on 5,328 unexpanded quotients, the exact minimum of \(R-\mathrm{rad}\) was **\(2\sqrt2\)**. At each tested cycle length \(n\), the unique minimizing tuple had \(k=l=4,\ t=0,\ a=b=1\): both hubs contact \(\{0,2,4,6\}\). BFS gave \(\mathrm{rad}=n/2-2\). The edge degree-products \(4,8,16\) occur \(n-8,8,8\) times, respectively, so
\[
R=\frac{n-8}{2}+\frac8{\sqrt8}+\frac8{4}
  =\mathrm{rad}+2\sqrt2.
\]

For **partially overlapping contact sets**, with neither containing the other and at least one hub cloned, the minimum margin was between \(3.222106272543\) and \(3.222106272563\). A minimizer is \((n,k,l,t,a,b)=(32,4,4,2,1,2)\). Its radius is 14 and its exact margin is
\[
11+\frac2{\sqrt6}+\frac2{\sqrt8}+\frac6{\sqrt{10}}
+\frac1{\sqrt{12}}+\frac2{\sqrt{16}}+\frac9{\sqrt{20}}-14.
\]

Cloning **did** lower \(R\) relative to \((a,b)=(1,1)\) in 33,698 tuples without changing the radius. But among those strict decreases, the *smallest* resulting margin was \(13.7865672535\ldots\), attained for example at \((48,4,16,2,1,2)\) with radius 10. The comparisons used integer-square-root bounds on each edge weight and exact radical coefficients for ties. Thus the proposed mechanism is real but does not approach a violation on this grid; the unrestricted conjecture remains unsettled.
