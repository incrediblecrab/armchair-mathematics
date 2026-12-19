REPORT:

**No counterexample.** For the specified involution-invariant heights, the minimum of \(Q=-\chi_M([L_D^{-1}])\) among big nef classes was exactly **zero** at each of \(h=4,5,6\). Every negative reduced score failed a necessary interval inequality.

| \(h\) | Least completions tested | \(Q<0\) | Rejected by cuts 1 / 2 / 3, in order | \(V\) of a big nef example with \(Q=0\) |
|---:|---:|---:|---:|---:|
| 4 | 5,423 | 1,077 | 1,041 / 30 / 6 | 35 |
| 5 | 13,254 | 1,990 | 1,745 / 230 / 15 | 47 |
| 6 | 29,028 | 3,596 | 3,136 / 454 / 6 | 59 |

**Exact rejection certificate.** Label the binary vectors by their integer bitmasks, so \(T=\{2,\ldots,7\}\). The three cuts are the point–plane intervals
\[
[8,\{2,3,8,9,10,11\}],\qquad
[8,\{2,4,6,8,10\}],\qquad
[10,\{2,3,8,9,10,11\}].
\]
Each requires \(\sum_{p\in L\subset H}c_L\le b_H\): the sets \(L\setminus\{p\}\) partition \(H\setminus\{p\}\), so summing the interval mass inequalities proves the cut.

The enumeration kept the three central pair weights independent and tested all 54 admissible plane-increment patterns before imposing the height cap. At fixed central heights, plane heights, and set of exterior lines of weight two, every unfixed exterior line was assigned its least allowed weight, \(\max(0,\lceil(B_L-a)/2\rceil)\). Raising an optional weight from zero to one leaves \(Q\) unchanged and cannot repair any of the three cuts. Thus the rejection covers nonminimal completions as well. On all 47,705 tested profiles, the reduced score agreed exactly with both the full rank-four formula and the signed blowup Euler calculation.

The proposed overload mechanism also fails directly. Let \(\mathcal P=\{\{2,3\},\{4,5\},\{6,7\}\}\), and let \(n_X\) count the pairs in \(\mathcal P\) seen by \(X\). Here every exterior line has \(n_X\ge1\), and
\[
d'-\sum_{i\in\mathcal P}r_i
=a+2-B_K+\sum_{X\in S}(n_X-1)\ge0.
\]
The first term is nonnegative by \([K,E]\), since \(c_K=1\) and exactly three planes contain \(K\). The negative-score exclusion above does not rely on treating overload as a sign test.

**Sharpness.** An explicit equality family has \(a=h+2,\ b_T=h\) for every integer \(h\ge4\). Its nonzero line weights are \(c_{\{2,3\}}=1,\ c_{\{6,7\}}=h-2,\ c_J=2,\ c_K=1\). Its other nonzero plane weights are
\[
\begin{aligned}
b_{\{2,3,8,9,10,11\}}&=3,&
b_{\{2,4,6,8,10\}}=b_{\{2,5,7,8,10\}}&=2,\\
b_{\{4,5,8,9\}}&=1,&
b_{\{6,7,8,9\}}&=h,&
b_{\{6,7,10,11\}}&=h-2.
\end{aligned}
\]
Integral mass witnesses were checked on all 327 strict intervals for both the \(h=4\) seed and the height increment \(z'(F)=\mathbf1_{\{6,7\}\subseteq F}\). Their sums certify nefness for the whole family. Exact substitution gives \(V=12h-13>0\) and \(Q=0\). Thus this search attains the conjectured bound but does not violate it.
