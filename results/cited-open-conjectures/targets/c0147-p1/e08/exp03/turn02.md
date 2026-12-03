REPORT:

**No counterexample in the 17 cases tested.** For \(k=2\), \(\mu=(2r+2,2r+1,2r)\), \(\lambda=(2r+1,2r+1,r+1,r)\), and \(4\le r\le20\), exact division gave **21,131 positive coefficients**, no negative coefficients, and no internal zeros. Each normalized Schur coefficient \(N_r(q)\) has support exactly \([r,\,6r^2+20r+6]\). Its coefficients are palindromic and unimodal on that interval, beginning \(1,\,6r+4\).

There is an exact certificate explaining why the subtraction does not produce a negative coefficient. Write \([j]=(1-q^j)/(1-q)\). Orthogonalizing \(U=m_{(2,1)}+u\,m_{(1,1,1)}\) against \(m_{(1,1,1)}\) using (2.1), then expanding the three-variable constant term, gave
\[
u=\frac{(1+q)^2(2q^2-q+2)}{[5]},\qquad
Z=\frac{6(1+q^2)^2[7]}{[5]}.
\]
With \(T=2r+6\) and \(H_2=\prod_{c\in\mu}[\operatorname{arm}(c)+1+2\operatorname{leg}(c)]\), the two-pairing expression becomes
\[
N_r=
q^r[2]\frac{H_2}{(1+q^2)^2[7]}
\left(
[5]\bigl([T][T-2]-q^{T-2}\bigr)
+q(1+q^2)[T][T-2]
\right).
\]
Here \([T-1]^2=[T][T-2]+q^{T-2}\), and \([T][T-2]\) already contains \(q^{T-2}\), so the parenthesis is coefficientwise nonnegative. The leg-zero row of length \(2r\) supplies distinct factors \([4],[8],[7]\) in \(H_2\); dividing each of \([4]\) and \([8]\) by \(1+q^2\) leaves a nonnegative polynomial. Thus the quotient introduces no negative coefficients either.

An independent six-variable Schur alternant expansion matched the signed numerator for every tested \(r\). This rules out the proposed counterexample family over the specified range, not Haglund’s conjecture in general.
