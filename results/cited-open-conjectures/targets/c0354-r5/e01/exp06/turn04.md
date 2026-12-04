REPORT:

**No counterexample. The proposed Hilton–Milner perturbation is strictly smaller than a valid product for every allowed \(d\), not just in the tested range.** This rules out the hypothesis, not the conjecture.

The exact sweep covered \(2\le p=q\le128\), \(1\le a\le128\), \(b=a+1\), and every \(2\le d\le b\). All 16,256 tied splits attained the global product benchmark \(2^nB_n\). Of 1,048,512 perturbations, none won or tied. The largest integer difference was \(-29\): at \((n,p,q,a,b,d)=(10,2,2,1,2,2)\), direct enumeration gave 81 members versus 110 for the best product, with minimum intersection and minimum common omissions both exactly 2. Taking \(d=b\) was best at 16,129 of the 16,256 splits, but never erased the deficit.

**Exact obstruction.** Write \(L_m(r)=\sum_{j=0}^r\binom mj\), let \(F_d\) denote the perturbed family’s cardinality, and let
\[
T_j=L_{x+j}(a+j/2)L_{y-j}(b-j/2),\qquad j=2,4.
\]
Both \(T_2\) and \(T_4\) are valid product sizes. Put \((u,v,w)=(L_x(a-1),L_x(a),L_x(a+1))\), \(t=b-1\), \(m=y-4\), \(k=\binom mt\), and \(z=\binom m{t-1}\). For \(d=2\), grouping the traces by their five possible sizes and applying Pascal’s identity gives
\[
F_2=(1-\lambda)T_2+\lambda T_4
-\bigl[w+2v-\lambda(w+2v+u)\bigr](k-z)-(w-u)z,
\qquad
\lambda=\frac{(a+2)(x-a+1)}{(x+1)(x+2)}.
\]
Here \(0<\lambda\le2/3\), \(k\ge z>0\), and \(w>v>u\). Thus the bracket is positive and the final subtraction is strict.

For \(d>2\), put \(s=d-2\). Relative to the transfer \(h=i\), only four occupancy pairs change. The gains come from \((0,d),(1,d)\); compared with \(d=2\), they require \(s\) additional fixed points to be present in a subset of size at most \(t-1\) on the remaining \(m\) coordinates. The losses come from \((1,0),(2,0)\); they require those points to be absent in a subset of size at most \(t\). Within each size level the weights are constant and nonnegative. Hence at most the fraction \(\alpha=\binom{t-1}{s}/\binom ms\) of each gain survives, while at least that fraction of each loss survives, since \(m-t\ge t-1\). As \(d\le b\), \(\alpha>0\). Therefore
\[
F_d\le(1-\alpha)T_2+\alpha F_2
<\max(T_2,T_4)\le 2^nB_n.
\]
This also explains the 4,227 gains over \(T_2\) in the separate unequal-split sweep: every one still lost to \(T_4\).
