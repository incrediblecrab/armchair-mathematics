REPORT:

No counterexample was found. All **138,171 coefficients** tested were strictly positive, with no zeros or negatives. The scan covered all 329 prescribed minors: 71 principal and 258 with unequal gaps, for \(3\le r\le20\), \(p+q\in\{2,4,8,2r\}\), and \(1\le p\le q\).

The subtraction from the \(P_0=1\) border never removed more than **\(5/7\)** of the corresponding unbordered coefficient. That maximum occurred at \(I=J=(0,1,2)\): for \(x^3ab^2\), the difference was \(21-15=6\). At every rank the smallest coefficient occurred at \(p=q=1\) and an endpoint of the \(a,b\) degree range. As an unequal-gap example, for \(I=(0,1,2)\), \(J=(0,3,4)\), the coefficients of \(x^3a^u b^{7-u}\), in increasing \(u\), were
\[
(480,\ 5340,\ 21318,\ 40883,\ 40883,\ 21318,\ 5340,\ 480).
\]

For exact recovery, I set \(b=1\), formed \(C_n=[x]P_n\) and \(E_n=[x^2]P_n\) from (8.1), and interpolated \([t]\det(A+tB)-w^\mathsf T\operatorname{adj}(A)v\) through degree \(D-r\). Chinese remainder reconstruction used a modulus product exceeding \(2r!(p+q+2r-3)^D\), twice an absolute coefficient bound from the unsigned determinant expansion. By homogeneity, each recovered \([a^u]\) is exactly the original coefficient of \(x^ra^ub^{D-r-u}\).

The border-subtraction hypothesis is ruled out on the specified grid. This evidence favors joint positivity but does not prove Conjecture 8.1.
