REPORT:

**No counterexample.** The exact scan tested all 8,349 triples with \(1\le r\le22\), \(2r\le n\le2r+32\), and \(1\le s\le r\). Of these, 22 were disconnected and 55 were distance-regular. Exactly 21 had diameter \(d\ge5\): the doubled Odd graphs \((n,r,s)=(2r+1,r,r)\), \(2\le r\le22\). In every one, \(i=d\) was the unique maximizer. The distance-two counts extend this conclusion to **all parameters in the proposed family**.

Put \(\delta=n-2r\), \(a=r-s\), and \(b=a+\delta\). Two same-sheet \(r\)-sets at exchange distance \(h\) have exactly
\[
p_h=\sum_t\binom ht^2\binom{r-h}{a-t}\binom{r+\delta-h}{s-t}
\]
common neighbors, taking invalid binomials as zero. A summand is positive exactly when \(\max(0,h-s,h-b)\le t\le\min(h,a,s)\), so \(p_h>0\) precisely for \(0\le h\le H=\min(r,2s,a+b)\).

If \(H=0\), the double is disconnected. If \(H=r\), every same-sheet vertex is within two steps, so \(d\le3\). If \(2\le H<r\), both \(h=1\) and \(h=H\) occur at graph distance two; distance-regularity therefore requires **\(p_1=p_H=c_2\)**. Substitution gives these exact bounds:

| Case | \(p_H\) | Lower bound for \(p_1/p_H\) |
|---|---:|---:|
| \(H=2s<r\) | \(\binom{2s}{s}^2\) | \(2s/(s+1)\) |
| \(H=a+b<r\) | \(\binom{H}{a}^2\) | \(\displaystyle\frac{H}{b+1}\frac{\binom{2b}{b}}{\binom{H}{a}}\) |

The first bound minimizes \(p_1\) at \(r=2s+1,\delta=0\) for fixed \(s\); equality \(p_1=p_H\) requires \((n,r,s)=(6,3,1)\). The second minimizes \(p_1\) at \(r=H+1\) for fixed \(a,b\). For \(a=0\) its bound exceeds one since \(b=H\ge2\). For \(a\ge1\), both factors are at least one, with simultaneous equality only at \(a=b=1\); this leaves \((6,3,2)\). Exact vertex-level BFS for both exceptional triples gave layer sizes \((1,9,18,11,1)\), hence \(d=4\), where (2) has no interior competitor.

The remaining case \(H=1<r\) forces \(a=0,\delta=1\): the doubled Odd graph. Complementing the sets on one sheet turns it into the inclusion graph of the \(r\)- and \((r+1)\)-subsets of a \((2r+1)\)-set. Thus \(d=2r+1\), \(k=r+1\), and the inward counts are \(c_{2t}=t,\ c_{2t+1}=t+1\). The base relation has eigenvalues \(P[j,r]=(-1)^j(r+1-j)\), so the double has \(\theta_1=r\). Substituting these data into the paper’s cosine recurrence gives the exact score
\[
F_i=i^2\frac{1-u_1}{1-u_i}=
\begin{cases}
(d-1)i/d,&i\text{ even},\\[2pt]
(d-1)i^2/(di-1),&i\text{ odd}.
\end{cases}
\]
For odd \(i<d\), \(i/d<i^2/(di-1)<(i+1)/d\), since \((d-1)i>1\). Hence the scores strictly increase, with \(F_d=d^2/(d+1)\). This rules out the entire hypothesis as a source of counterexamples; it does not settle the conjecture for other distance-regular graphs.
