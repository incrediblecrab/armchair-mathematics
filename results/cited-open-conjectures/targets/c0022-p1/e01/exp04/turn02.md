REPORT:

No counterexample exists in the mixed-angle branch. The only distance-regular graph in the entire integral family is the Gosset graph \((n,m,s)=(8,2,1)\), and its maximum in (2) occurs uniquely at \(i=d=3\).

Exact BFS on the orbits indexed by sign and intersection size tested all 384 admissible parameter pairs with \(m\le64\). Only the Gosset graph passed. The following common-neighbor count extends the exclusion to **all** \(m\).

Take vertices \((+,R)\) and \((-,Y)\) with \(|R\cap Y|=\ell\), and put \(t=n-2m\). They are nonadjacent for \(\ell>0\). A positive common neighbor must choose \(m-s\) elements from \(R\setminus Y\) and \(s\) from outside \(R\cup Y\); negative common neighbors give the same count. Thus
\[
N_\ell=2\binom{m-\ell}{m-s}\binom{t+\ell}{s}.
\]
For \(s\ge2\), both \(N_1\) and \(N_2\) are positive because \(t=2ms/(m-s)>2s\). Both pairs therefore have graph distance two. Yet
\[
\frac{N_2}{N_1}=\frac{(s-1)(t+2)}{(m-1)(t+2-s)}<1,
\]
since the denominator minus the numerator is \(ms+2m-s>0\). This violates distance-regularity at shell two. For the proposed \(a=3\) case, \((n,m,s)=(18,6,2)\), the two counts are **210 and 56**.

For \(s=1\), integrality of \(n=2m+2+2/(m-1)\) leaves only \(m=2,3\). At \((9,3,1)\), same-sign and opposite-sign edges have respectively 17 and 18 common neighbors, violating distance-regularity at shell one. At \((8,2,1)\), the computed intersection array is \(\{27,10,1;1,10,27\}\). Its shell matrix has eigenvalues \(27,9,-1,-3\); the normalized \(\theta_1=9\) cosine sequence is \((1,\tfrac13,-\tfrac13,-1)\). Hence the squared-distortion terms at distances \(1,2,3\) are exactly \(1,2,3\). This settles the branch, not the general conjecture.
