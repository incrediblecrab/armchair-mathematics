REPORT:

No counterexample among the eight requested neighbors at \(k=3\). Six Schur coefficients were strictly positive throughout their support, with 1,110 positive coefficients of \(q\) in total. The other two vanished identically. This rules out the tested neighbors, not a counterexample elsewhere.

**Exact certificate.** Set \(h=5+3m\), \(\beta=(h,h,h,1)\), and let \(C_r\) be the normalized Schur coefficient for adding a box to row \(r\) of \(\zeta=((m+2)^7,m+1,m)\). Write \([j]=1+q+\cdots+q^{j-1}\) and \(L_\beta=\prod_{c\in\beta}[\operatorname{arm}(c)+3(\operatorname{leg}(c)+1)]\). For each tested \(m=0,1,2\), the three-variable constant terms and exact Pieri division \(L_\beta R_\lambda/R_\beta\) gave
\[
K_h=\frac{L_\beta[2]^2[5][6][9][h+10]}
 {[h][h+1][h+4][h+5][h+7][h+8][h+11]},\qquad
C_1=q^{9m+10}[2][11]K_h,\qquad
C_9=q^{9m+12}[8]K_h.
\]
Every denominator factor cancels an actual cell factor of \(L_\beta\): the first two columns of the three length-\(h\) rows supply six factors, and cell \((3,3)\) supplies \([h]\). Thus both results are monomials times products of \(q\)-integers; their positivity does not depend on sampling degrees.

| \(m\) | Support of \(C_1\) | \(C_8\) | Support of \(C_9\) |
|---:|---:|---|---:|
| 0 | \(10\)–\(106\) | Known zero, skipped | \(12\)–\(104\) |
| 1 | \(19\)–\(196\) | Exactly zero | \(21\)–\(194\) |
| 2 | \(28\)–\(313\) | Exactly zero | \(30\)–\(311\) |
