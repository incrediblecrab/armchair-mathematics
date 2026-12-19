REPORT:

The subdivided-cut family is ruled out: \(R>\lambda_2+1\) for every allowed \((k,s,t,r)\). It gives no counterexample to #643; the general conjecture remains open.

For \(4\le k\le24\), all **28,336** parameter tuples had strictly positive gap \(G=R-(\lambda_2+1)\), certified by rational bounds on the edge sum and either a Schur bound or exact quotient inertia. At every \(k\), the unique minimizing triple was \((s,t,r)=(2,2,1)\). These minima decreased strictly with \(k\). The smallest in the scan, at \(k=24\), satisfies
\[
0.357051121503<G<0.357051122062.
\]
For an independent certificate, join two \(K_{24}\)'s by a \(K_{2,2}\) cut and subdivide one cut edge once. The degree-pair edge counts are \(2,462,88,5\) for \((2,25),(23,23),(23,25),(25,25)\), respectively. Thus \(R=(2333+88\sqrt{23}+23\sqrt2)/115\). Direct factorization of the full \(A+I\) gives \(\lambda_2+1\) as the unique root in \((23,24)\) of \(x^3-23x^2-22x+22\), with exactly one eigenvalue above \(24\).

For \(k\ge25\), put \(q=R-1\). Deleting the subdivision vertices leaves \(k^2-st+r\) complement edges, and their incidence columns have Gram matrix \(I+J\). Hence if \(\lambda_2\ge q\), the complement and Schur bounds give
\[
q+1\le k-\frac{st-r}{2k}+\frac{r+1}{q}.
\]
The supplied bound \(R_0\ge k-st/[3(k-1)]\) gives both \(R_0\ge k-st/(2k)\) and \(q\ge3k/5\). Substituting \(q+1=R_0+r\eta\) therefore forces \(k\eta\le \tfrac12+k(r+1)/(rq)\le23/6\). But \(k<D,E<2k\) gives \(k\eta>\sqrt{k}-1\ge4\), ruling out even equality.
