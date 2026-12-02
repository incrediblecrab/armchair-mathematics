REPORT:

No counterexample occurs in the proposed gap family: all 16 tested coefficients are **strictly positive for every integer \(g\ge3\)**. For \(I=(0,1,g,g+1)\) and \(J=(0,2,g+1,g+4)\), these are the coefficients \(F_{d,p}(g)\) of \(x^{4g+9-d}a^p b^{d-p}\), with \(8\le d\le14\) and \(4\le p\le\lfloor d/2\rfloor\).

I expanded the determinant directly from (8.1) through shape degree 14 at \(g=3,\ldots,32\). Setting \(t=g-3\) and dividing by the positive Vandermonde product \(V(g)=6g^2(g-1)^2(g+1)^2(g+2)(g+4)\), I interpolated each quotient \(Q_{d,p}(t)=F_{d,p}(3+t)/V(3+t)\) over the rationals using the degree bound \(2d-12\). Every quotient attained that degree and matched every direct evaluation. **All 204 monomial coefficients of the 16 quotients were positive**; the smallest was \(51505753/3110400\). Exact real-root isolation likewise found no root on \(t\ge0\).

For example,
\[
Q_{8,4}(t)=\frac{3808t^4+55400t^3+304728t^2+749074t+692521}{144},
\qquad F_{8,4}(3)=581717640.
\]
Thus a late sign change is ruled out, not merely unobserved. These layers support the joint-positivity conjecture but do not settle it for other coefficients or minors.
