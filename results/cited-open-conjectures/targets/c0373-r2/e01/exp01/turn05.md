REPORT:

**No counterexample. Every \(P_n\) for \(1\le n\le1280\) is \(\infty\)-log-concave**, including outside the Tracy–Widom window. This rules out the proposed failure at every depth for those \(n\), but leaves larger \(n\) open.

Across all 24,561 window sites for \(64\le n\le1280\), the fifth-order margin \((b^2-ac)/b^2\), with \(a,b,c\) taken from \(L^4(P_n)\), had a unique minimum at \((n,k)=(1275,78)\). Its certified enclosure was
\[
\frac{555187637214}{10^{12}}\ \le\ \frac{b^2-ac}{b^2}\ \le\ \frac{555187637215}{10^{12}}.
\]
The minimum decreased from about \(0.76014\) on the initial range \(64\le n\le256\) to \(0.55519\) on the extended range. Both minima occurred at the right edge of the window, but neither was close to a sign change.

**All-depth certificate.** For each positive iterate, put \(q_k=a_{k-1}a_{k+1}/a_k^2\), with endpoint ratios zero. Exact outward-rounded integer bounds certified \(q_k<1\) throughout each row until \(\max_k q_k\le3/8\). Every row reached that bound by depth eight: the numbers first certified at depths \(0,\ldots,8\) were respectively \(7,5,12,24,47,96,190,380,519\). This finite computation settles all later depths because the ratios after one more application of \(L\) satisfy
\[
q'_k=\left(\frac{q_k}{1-q_k}\right)^2(1-q_{k-1})(1-q_{k+1})
\le \left(\frac{3/8}{1-3/8}\right)^2=\frac9{25}<\frac38.
\]

The inputs through \(n=384\) were exact counts from Toda and the exact right-shoulder formula. For \(385\le n\le1280\), Toda gave exact counts through \(k=144\). Beyond that, the Bessel occupation count \(A_{n,k}\) was used as a **bound**, not assumed equal to \(P_{n,k}\): writing \(m=2k+2\), the excess \(A_{n,k}-P_{n,k}\) lies between zero and \(4^m\binom nm^2(n-m)!\), and is zero if \(m>n\). Indeed, excess occupancy requires \(\lambda_2\ge k+1\), so by Greene’s theorem some \(m\) positions are covered by two increasing subsequences. Once their positions and values are chosen, two-coloring each set gives at most \(4^m\) arrangements. These bounds sufficed for every row certificate; no asymptotic approximation was needed.
