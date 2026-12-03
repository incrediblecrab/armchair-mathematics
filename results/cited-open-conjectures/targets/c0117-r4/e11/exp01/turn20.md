REPORT:

**No counterexample to Conjecture 1.3 was found.** Grouping the four tableaux by their latest first hit fails, but marking the first hit of **one** tableau gives an exact decomposition whose terms are provably nonnegative for every \(s\ge 2k^2\). The marked grouping remains promising in the intervening range; its positivity there is not proved.

The smallest obstruction to the original grouping is \(s=k=2\). The proposed core \(\|v\|^2\|A^2v\|^2-\|Av\|^4\) equals \(1\), while the two crossing groups are \(-5\) and \(4\). Thus the auxiliary margin is zero, and **the entire core cannot be retained as a separate nonnegative summand**. This is not a counterexample to the paper: the corresponding full coefficient is \([x^4](P_2P_4-P_3^2)=22-18=4\).

For the successful regrouping, write \(v=v_{s,k}\), \(w=v_{s,k-1}\), \(H=\|v\|^2\), \(L=\|w\|^2\). Let \(e_r\) count tableaux at each endpoint whose first hit of width \(k\) is at step \(r\), so \(\sum_r e_r=v\). With \(B_k\) denoting the step into width \(k\), put
\[
y_r=B_k^*A_ke_r,\quad y=\sum_r y_r,\quad
u=B_{k+1}^*A_{k+1}v_{s,k+1},\quad q=\langle w,y\rangle,\quad g=\langle v,u\rangle .
\]
The Young-lattice down identity gives
\[
h_k(s)Q_{s+1}(k)-h_k(s+1)Q_s(k)
=\underbrace{H\|u\|^2-g^2}_{\ge0}+\sum_{r=k}^s Z_r,
\]
where
\[
Z_r=(s+1)L\langle v,e_r\rangle+L\langle u,e_r\rangle
 +(2g-L-q)\langle w,y_r\rangle-H\langle y,y_r\rangle .
\]

**Exact positivity region.** Put \(j=k-1\), \(k\ge2\). For \(s\ge k^2\), bounded-width growth gives \(g/H\ge s-k^2\); the hook-ratio bounds give \(L+q\le jH\) and \(y\le [(s^2-j^2)/(s+j^2)]w\) componentwise. Consequently every \(Z_r\ge(s+1)L\langle v,e_r\rangle>0\) whenever
\[
s^2-(5k-3)s-(2k^2+k-2)(k-1)^2\ge0.
\]
Substituting \(k=2+x,\ s=2k^2+v\) gives a polynomial with nonnegative coefficients, proving the stated uniform cutoff. The sharper quadratic certifies every first-hit group at \(k=21\) from \(s=654\). Combined with the supplied row checks through size 520, it settles **this auxiliary inequality** for every size at widths \(k\le18\).

In exact tableau tests, the displayed allocation had **7,139 positive groups, one tie, and no negatives** over all \(2\le k\le s\le35\). A second allocation of the same crossing terms had **131,130 positive groups, one tie, and no negatives** for \(2\le k\le\min(s,23)\), \(s\le120\); after division by \(\langle v,e_r\rangle\), its latest-hit group was always the smallest. Both allocations also had nonnegative Newton-coefficient certificates on all **703** rays \(s=k+d,\ r=k+a,\ 0\le a\le d\le36,\ k\ge d+2\). The evidence favors the conjecture, but these certificates concern one auxiliary margin, not the full convolution in all degrees.
