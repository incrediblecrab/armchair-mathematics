REPORT:

**No counterexample in 148 exact Schur-coefficient polynomials.** I tested \(b=2\) for \(3\le r\le20\), \(k=2,3\), and \(b=3,4\) for \(3\le r\le10\), \(2\le k\le8\). Across degrees \(0,\ldots,D\), there were **64,759 positive coefficients, 2,284 zeros, and no negatives**, where \(D=\sum_{c\in\mu}(\operatorname{arm}(c)+k(\operatorname{leg}(c)+1)-1)\). Every polynomial had support exactly \([r,D-r]\), endpoint coefficients \(1\), and coefficients weakly increasing to the midpoint.

I computed \(s_\lambda[B(1+z)]\) through \(z^b\) by Jacobi–Trudi, eliminated the monic two-variable Macdonald polynomials in order, and multiplied the last coefficient by \(H_k(\mu)\). For all 36 cases with \(b=2\), the entire polynomial also agreed with exact division of the logged formula by \(\prod_{a=2}^{3r-2}[a+2k]\). The first perturbation, \(\mu=(10,3)\), \(\lambda=(7,4,2)\), \(k=2\), has support \([3,64]\) and begins
\[
q^3+14q^4+102q^5+515q^6+2024q^7+6595q^8.
\]

**At \(k=2\), the perturbation is positive for every \(r\ge3\), not just the tested range.** Write \([j]=1+\cdots+q^{j-1}\) and \(m=3r+3-b\). For \(b=2,3,4\), the exact normalized Schur coefficient is
\[
N=q^r[b][2][r+1][m+2]\,\frac{H_2(\mu)}{[m+1]}.
\]
Indeed, splitting the tableaux between the alphabets \((1,q)\) and \(z(1,q)\) gives no terms below \(z^{b-1}\); the coefficients at \(z^{b-1}\) and \(z^b\) are respectively \(q^{r+1}[r+1][b]\) and \(q^r[2][b]([r+2]+q[r])\). Subtracting the former times the Macdonald basis coefficient \([2][m]/[m+1]\) gives the displayed formula after normalization. Cell \((1,b)\) supplies \([m+1]\) in \(H_2(\mu)\), so the quotient is literally a product of \(q\)-integers.

This family is therefore ruled out at \(k=2\) and unpromising in the higher-\(k\) ranges tested. The evidence favors Haglund’s conjecture but does not prove it.
