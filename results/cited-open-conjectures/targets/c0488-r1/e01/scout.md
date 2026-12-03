I don’t know an explicit counterexample. The classical evidence points toward the formula: a counterexample would also contradict the Eisenbud–Green–Harris conjecture. Of the three proposed searches, **the cubic determinantal search can be ruled out at the Hilbert-function stage**. The cyclic and ternary searches remain open here.

**1. Cyclic orbits: use lattice ideals, with an independent check on every face.** Eisenbud and Sturmfels’ *Binomial Ideals* is the classical reference. Over \(\mathbb C\), on a support \(T\) that passes the mixed-support test, the all-ones point on \(T\) is a solution. Thus a rank defect really does give a positive-dimensional stratum; there is no remaining consistency condition. At full rank, the Smith index counts distinct points. A useful check is that this index must be divisible by
\[
\frac{n}{\gcd\bigl(n,\{A_i-A_j:i,j\in T\}\bigr)},
\]
because that is the orbit length of **every** point on that support. In particular, for \(n=36\) the full torus contributes either \(36\) or \(72\) points if the base locus is finite: the index is a multiple of \(36\), and Bézout caps the *total* at \(81\). This leaves the coordinate faces worth counting even when the full-torus index is only \(36\).

**2. Ternary orbit unions: use projective Reed–Muller duality as a second rank certificate.** Sørensen’s projective Reed–Muller codes and Wei’s generalized Hamming weights are directly applicable. Let \(C_j\) be the degree-\(j\) evaluation code on the full ternary projective space. For the two proposed cases, the quartic parity-check spaces are particularly simple:
\[
(C_4)^\perp=
\begin{cases}
C_2+\langle\mathbf1\rangle & (m=3),\\
C_4+\langle\mathbf1\rangle & (m=4).
\end{cases}
\]
The extra constant vector matters. The dual dimensions are respectively \(11\) and \(61\). Consequently, \(|Y|-\operatorname{rank}E_Y\) is exactly the dimension of the dual codewords supported inside \(Y\). In \(\mathbb P^3\), this lets one certify any apparent quartic rank drop using only the ten quadratic monomials and the constant, evaluated on the **complement** of \(Y\). It is an independent check on orbit-mask arithmetic, not an assumption that the rational-point count equals the geometric count.

**3. Determinantal residuals: eliminate \(d=3\) before specialization.** Eagon–Northcott gives the Hilbert function, and classical complete-intersection Cayley–Bacharach duality gives the proposed residual dimension. For an expected-codimension-four matrix, every column must occur in a minor of degree at most three if its ideal is to contain four cubic parameters: deleting an unused column puts all the cubics in a maximal-minor ideal of height at most three. This leaves only the following profiles, up to permutation:

| Possible cubic profile | Eagon–Northcott consequence |
|---|---|
| \(t=3\), all entries linear | \(\operatorname{reg}(S/I_Y)=2\), so \(n-h_Y(4)=0\). |
| \(t=2,\ a=(0,0)\), column degrees \(1,2\), with \(p\) columns of degree \(2\) | At least two columns must be linear; otherwise all cubic minors vanish where the sole linear column vanishes, or there are no cubic minors. Thus \(p\le3\), and \(\operatorname{reg}(S/I_Y)=1+p\le4\), so \(n-h_Y(4)=0\). |
| \(t=2,\ a=(0,1)\), all \(b_j=1\) | The \(h\)-vector is \((1,4,10,10,5,1)\), so \(n=31\), \(h_Y(4)=30\), and the deficiency is \(1\). |

Thus **none gives the five quartic dependencies needed for nine residual cubics**. Even the exceptional last row gives only \(81-31=50\) residual points against \(H'_2(3,4)=63\) for five cubics. This excludes the proposed cubic numerical screen, not the quartic one.

The reason to take the conjectured bound seriously is the **lex-plus-powers connection**. Choose \(m\) forms in \(W\) cutting out a finite complete intersection, then reduce the point ideal by a hyperplane missing that intersection. Eisenbud–Green–Harris would replace the resulting Artinian ideal by a monomial ideal containing \(x_1^d,\ldots,x_m^d\) with the same Hilbert function. At least \(r-m\) monomials of degree at most \(d\) are then missing from the standard monomials in the exponent box \(\{0,\ldots,d-1\}^m\). The classical box-shadow bound used by Heijnen and Pellikaan gives exactly the stated filtered-lex count. Abedelfatah proved the needed lex-plus-powers result when the regular sequence splits into products of linear forms. That gives a practical exclusion test across all three searches: **a candidate containing such a regular sequence cannot be a counterexample**.
