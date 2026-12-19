REPORT:

No counterexample was found. All 34 normalized Schur polynomials at the targeted specializations had contiguous support, with **25,827 strictly positive coefficients** in total. Every polynomial had endpoint coefficients 1 and was weakly increasing to its midpoint.

For a two-row source \(\mu=(a,b)\), put \(D=\binom a2+\binom b2+kb+(k-1)(a+b)\). The exact supports were:

| Family | Parameters tested | Cases | Support |
|---|---|---:|---|
| \((3m-2,3m-4)\to(3m-3,2m-2,m-1)\) | \(4\le m\le12,\ k=4\) | 9 | \([m-1,D-(m-1)]\) |
| Rectangle complement | \(m=4,6,8;\ u=3,4,5;\ 1\le h<m/2;\ k=u+1\) | 18 | \([L,D-L]\), \(L=m(u-1)^2+h\) |
| \((5r,5r)\to((2r)^4,r+1,r-1)\) | \(2\le r\le8,\ k=4\) | 7 | \([8r+1,D-(8r+1)]\) |

**Exact first-seed polynomial.** Write \([j]=1+q+\cdots+q^{j-1}\). For \((10,8)\to(9,6,3)\) at \(k=4\), the full normalized coefficient factors as
\[
q^3[8]!\,[2][3][4]^2[5][8]\left(\prod_{j=10}^{16}[j]\right)R(q),
\]
where \(R\) is palindromic of degree 21 with coefficients in degrees \(0,\ldots,10\) equal to
\[
(1,1,2,3,3,4,5,4,6,4,5).
\]
This certifies positivity directly, not just at a numerical evaluation of \(q\). Its support is \([3,156]\).

I computed the polynomials by two-variable Macdonald–Cauchy projection, extracting the \(P_\mu\) coefficient of \(s_\lambda[(1+\cdots+q^{k-1})(y_1+y_2)]\) by constant-term orthogonality and multiplying by \(H_k(\mu)=\prod_{c\in\mu}[\,\operatorname{arm}(c)+1+k\operatorname{leg}(c)\,]\). All 18 direct rectangle projections agreed with the reduced projections **after exact cell-factor division**. In particular, \((11,9)\to(4^5)\) at \(k=4\) had support \([17,170]\) and began \(q^{17}(1+21q+231q^2+1769q^3+\cdots)\).

All 25 predicted zero controls vanished identically: the 18 rectangles at \(k=u\) and the seven balanced seeds at \(k=3\). Thus the first specialization after the forced zero produced positive coefficients throughout, not a sign failure. This search direction yielded evidence for Haglund’s conjecture, not a general proof.
