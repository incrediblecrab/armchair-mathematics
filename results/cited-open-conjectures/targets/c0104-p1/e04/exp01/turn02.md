REPORT:
**The factorial-Schur hypothesis is false at every tested layer, but no counterexample to joint Hankel-total positivity was found.** Across 51,204 partitions and all splits \(0\le p\le\lfloor d/2\rfloor\), the actual minor coefficients were positive in 537,510 cases, zero in 218, and negative in none. Symmetry covers the other splits.

| \((r,d)\) | Negative basis coefficients per split \(p\) | All partitions tested through weight | Positive actual coefficients | Zero |
|---|---:|---:|---:|---:|
| \((7,25)\) | 29 | 32 | 213,941 | 0 |
| \((6,20)\) | 49–50 | 34 | 166,331 | 0 |
| \((5,16)\) | 81–82 | 36 | 100,602 | 0 |
| \((4,13)\) | 107–110 | 38 | 43,106 | 56 |
| \((3,11)\) | 79 | 40 | 13,530 | 162 |

The negative signs have a uniform explanation. Write \(q=d-\binom r2\). For every \(r\ge2\) and \(q\ge1\), the coefficient of \(B_{(2q-1,1)}\) in \(F\) is exactly
\[
-\frac{\binom dp}{2^q q!}.
\]
Indeed, from (8.1), the leading term in \(n\) of \([z^m]P_n(1;za,zb)\) is \(n^{2m}(a+b)^m/(2^m m!)\). Thus the top joint index degree of the determinant is obtained from the kernel \(\exp(z(a+b)(i+j)^2/2)\). Factoring out the row and column exponentials and taking the lowest alternating row degree \(\binom r2\) gives the top homogeneous part of \(F\):
\[
\frac{\binom dp}{2^q q!}\left(\sum_v j_v^2\right)^q.
\]
At top degree, factorial Schur polynomials are ordinary Schur polynomials. In two variables, \((u^2+v^2)^q\) has coefficients \(1,0\) at \(u^{2q},u^{2q-1}v\), respectively. Hence its \(s_{(2q)}\) coefficient is \(1\) and its \(s_{(2q-1,1)}\) coefficient is \(-1\).

For a concrete contrast, at \((r,d,p)=(7,25,12)\) the \(B_{(7,1)}\) coefficient is \(-1300075/96\). Yet at the containing partition \((15,4,1,1,1,1,1)\), independent integer interpolation of the **original determinant** from (8.1), with \(I=(0,1,2,3,4,5,6)\) and \(J=(1,2,3,4,5,9,21)\), gave
\[
[x^{41}a^{13}b^{12}]M(I,J)
=63678399607967631321763676160>0.
\]
The negative sign therefore rules out this basis as a nonnegativity certificate, not the paper’s conjecture. The actual coefficients favor the conjecture without proving it.
