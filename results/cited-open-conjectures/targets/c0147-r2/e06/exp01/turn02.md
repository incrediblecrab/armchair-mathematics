REPORT:

**No counterexample occurs in the nine proposed cases.** For \(\mu=(3p,2p,p)\), \(\lambda=(3p-2,2p-1,p+1,2)\), \(p\in\{6,7,8\}\), and \(k\in\{2,3,4\}\), the normalized Schur coefficient \(F_\lambda(q)\) is strictly positive in every degree from \(3\) through \(D-3\) and zero elsewhere, where \(D=7p^2+(10k-9)p\). Both endpoint coefficients are \(2\) in every case. Across the nine polynomials, **4,407 coefficients were positive and none were negative**.

I computed \(G_\mu P_\mu/x^\mu\) by the four-variable Macdonald eigenvalue recurrence on the 36 exponents \(0\le d\le(2,3,2)\), with \(G_\mu=\prod_{c\in\mu}[\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)]_q\). Every polynomial division had zero remainder. Multiplying by \(\prod_{i<j}(1-x_j/x_i)\) and extracting \(z_1^2z_2^3z_3^2\) gave the Schur coefficient; all nine results satisfied \(F_\lambda(q)=q^D F_\lambda(1/q)\).

For the seed \((\mu,\lambda,k)=((18,12,6),(16,11,7,2),2)\), the support is exactly \(3,\ldots,315\). The first four coefficients are \(2,76,1474,19448\), and \([q^{159}]F_\lambda=9726801951173797315244008183850\). This rules out the proposed overlapping-transfer cases, not the unrestricted family or Haglund’s conjecture.
