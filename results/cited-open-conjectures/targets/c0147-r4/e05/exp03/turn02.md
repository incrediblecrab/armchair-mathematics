REPORT:

No counterexample among the nine targets. At \(k=3\), every tested Schur coefficient polynomial is strictly positive on the inclusive degree interval shown below and zero outside it. Across the nine polynomials, **1,734 coefficients are positive and none is negative**.

| \(m\) | \(\delta=(4,1,1)\) | \(\delta=(3,2,1)\) | \(\delta=(2,2,2)\) |
|---:|---:|---:|---:|
| 7 | \([7,161]\) | \([6,162]\) | \([7,161]\) |
| 8 | \([7,197]\) | \([6,198]\) | \([7,197]\) |
| 9 | \([7,236]\) | \([6,237]\) | \([7,236]\) |

For \(\mu=(m,m,m)\) and \(\lambda=(m-1,m-2,m-3,\delta)\), I computed \(s_\lambda[Y+qY+q^2Y]\) by Jacobi–Trudi with \(y_3=1\). Exact integer interpolation recovered the \(y_1,y_2\) coefficients. The \(q\)-coefficients of the central constant term were recovered in balanced base \(2^{112}\) without ambiguity: each has absolute value at most \(2^{18}9^{27}<2^{111}\). After multiplication by \(\prod_{\ell=0}^{2}\prod_{a=0}^{m-1}[a+1+3\ell]_q\), division by \(\operatorname{CT}(\Delta)\) had zero remainder in all nine cases. The signs reported above are those of the **final quotients**.

Every endpoint coefficient is \(1\). For each \(m\), the \((3,2,1)\) tail extends the support by one degree at both ends relative to the other tails, without introducing a gap or a negative coefficient. These nine targets are ruled out in every degree; the general conjecture remains undecided.
