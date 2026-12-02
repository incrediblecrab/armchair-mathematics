REPORT:

**No counterexample found.** Inequality (3) holds for the entire three-weight matching slice of \(KG(7,2)\), not just for the parameters sampled. The near-equality trend is real, but it approaches \(4/9\) from below. The hypothesis looks unpromising; unrestricted blow-ups with 21 independent weights remain unresolved.

**Exact certificate for the three-weight slice.** Give weight \(a\) to each matching pair, \(b\) to each pair between matching pairs, and \(c\) to each pair containing the unmatched point. Write \(x=3a,\ y=12b,\ z=6c\), so \(n=x+y+z\) and \(\omega=3\). For any positive semidefinite \(P\), define
\[
D_P=4n^2-9\sum_{e,f}w_e w_f(B_{ef}+P_{ef})^2.
\]
Then \(D_P\le 4n^2-9s^+\): the squared Frobenius distance from \(\sqrt W B\sqrt W\) to the negative semidefinite cone is \(s^+\), and \(-\sqrt W P\sqrt W\) belongs to that cone.

Two explicit choices cover all positive weights:

- **\(x\ge y\):** Let row \(k\) of \(L\) indicate the \(k\)-th matching pair and the two pairs joining its endpoints to the unmatched point. For \(P=L^\top(I-J/3)L\), exact expansion gives
  \[
  D_P=2y(x-y)+2(z-y)^2+y^2/4>0.
  \]
- **\(y\ge x\):** For \(P=\tfrac45 C^\top(I-J/7)C\), exact expansion gives
  \[
  4900D_P=x(23624y-8264x)+6793y^2+18416(x+y)z+5680z^2>0.
  \]

For \(b=c=1\) and \(a=10,100,1000\), exact root isolation put \(10^8s^+/n^2\) in \([31819622,31819623]\), \([42031637,42031638]\), and \([44180539,44180540]\), respectively. The induced \(K_{a,a,a}\) gives \(\lambda_1\ge 2a\), so
\[
\frac{4a^2}{(3a+18)^2}\le\frac{s^+}{n^2}<\frac49.
\]
Thus the limit is exactly \(4/9\), without a violation at any finite \(a\).

**Beyond the slice**, integer Gram certificates also covered every assignment of two positive weight levels to the 21 pairs (1,044 patterns up to relabeling, all weight ratios), every positive weighting supported on the seven cyclic pairs (360 weight-order cones up to symmetry), and all 12,000 sampled full-support assignments. The search for a certificate covering all 21 independent weights produced none; that leaves the general case open rather than supplying a candidate violation.
