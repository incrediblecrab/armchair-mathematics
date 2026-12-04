REPORT:

For a fixed integer target family \(T_m\), I obtained an explicit **good-prime threshold** \(B_T(m,s)\). For every prime \(p>B_T(m,s)\), the image of \(T_m\) has a circuit with at most \(s\) gates over \(\overline{\mathbb Q}\) if and only if it has one over \(\overline{\mathbb F}_p\). The equivalence holds for each gate layout separately.

Let \(H_m\) be the largest absolute coefficient of \(T_m\), or zero for the zero polynomial. Define
\[
E(0,d)=0,\qquad E(n+1,d)=2d^2+E(n,2d^2).
\]
Then a threshold is
\[
d=2^s,\qquad R=\binom{s+E(s,d)+d}{s},\qquad
\boxed{B_T(m,s)=R!\bigl(2^{2^s}+H_m\bigr)^R.}
\]
For the path polynomial on \(m\) vertices, one may replace \(H_m\) by \(m!\): there are at most \(m!\) unit-coefficient summands before collecting monomials. Thus this instance of the threshold requires no coefficient computation.

**Field-independent certificate bound.** Over an algebraically closed field \(K\), if finitely many polynomials \(f_j\) in \(n\) variables of degrees at most \(d\ge1\) have no common zero, then \(1=\sum_j h_jf_j\) with \(\deg h_j\le E(n,d)\). Here is a proof to make the characteristic independence explicit.

For \(n=0\), some \(f_j\) is a nonzero scalar, whose inverse gives the certificate. A nonzero scalar generator likewise settles any \(n\). Otherwise choose a nonzero generator \(f\) of degree \(b\ge1\). Since \(K\) is infinite, its top homogeneous part is nonzero at some vector. Taking this vector as the last coordinate direction and scaling \(f\) makes \(f\) monic of degree \(b\) in the last variable \(t\). Neither the coordinate change nor its inverse increases total degree. Write \(u\) for the other variables.

Modulo \(f\), form the matrix whose columns are the remainders of \(t^k f_j\), \(0\le k<b\), in the basis \(1,t,\ldots,t^{b-1}\). Its entries in \(K[u]\) have degree at most \(d+b-1\le 2d\): reducing \(t^b\) by the monic relation never increases total degree. At each \(u=a\), monicity ensures these are still the specialized remainders. The specialized generators have no common root in \(t\), hence have gcd \(1\). Their images therefore generate the unit ideal in \(K[t]/(f(a,t))\). Since every multiplier there is a linear combination of \(1,\ldots,t^{b-1}\), the columns span the whole \(b\)-dimensional space. Consequently the \(b\)-rowed square minors have no common zero in \(u\).

Each such minor \(\Delta\) has degree at most \(2db\le 2d^2\). It also has a representation by the original generators with multipliers of degree at most \(2d^2\). Indeed, for its square submatrix \(M\), multiply \(M\operatorname{adj}(M)=\Delta I\) by the first basis vector. This expresses \(\Delta\), modulo \(f\), as a sum of the selected \(t^k f_j\) with cofactor multipliers of degree at most \(2d(b-1)\). The difference is a multiple of \(f\) of degree at most \(2d^2\), since each lifted term has degree at most \(2d(b-1)+(b-1)+d\le 2d^2\). Its quotient by \(f\) also meets the bound.

Apply induction to the minors in \(n-1\) variables with degree bound \(2d^2\). Substituting their representations into the resulting certificate for \(1\) gives multiplier degrees at most \(E(n-1,2d^2)+2d^2=E(n,d)\), as claimed.

**Transfer for a layout.** Fix the gate types, predecessor indices, variable labels and output index. Use \(s\) scalar parameters \(z\), one per potential constant gate, leaving unused parameters free. Equate every coefficient in the ordinary variables of the symbolic output to that of \(T_m\). This gives integer equations \(F_\alpha(z)=0\) whose solutions are exactly the feasible parameter assignments, including after reduction modulo \(p\).

Their degrees are at most \(d=2^s\), and their coefficient heights are at most \(A=2^{2^s}+H_m\). For the latter bound, track the sum of absolute coefficients of each symbolic gate polynomial in all variables and parameters. Starting with a bound of \(2\), squaring the bound at each gate covers both multiplication and addition. Subtracting a target coefficient adds at most \(H_m\).

Form the integer matrix \(L\) with columns the coefficient vectors of
\[
z^\beta F_\alpha,\qquad |\beta|\le E(s,d),
\]
and rows all parameter monomials of degree at most \(E(s,d)+d\). There are \(R\) rows. Over either algebraic closure, the certificate bound shows that the layout is **infeasible** exactly when
\[
\operatorname{rank}L=\operatorname{rank}[L\mid e_1],
\]
where \(e_1\) represents the constant polynomial \(1\). Bounding the *multiplier* degree in the column definition is important: the matrix still captures every required certificate if a generator drops degree modulo \(p\).

Every \(k\)-rowed square minor of either matrix has absolute value at most \(k!A^k\le B_T(m,s)\) by the determinant expansion. For \(p>B_T(m,s)\), every nonzero integer minor remains nonzero, and zero minors remain zero. Both ranks are therefore preserved; extending the respective base fields to their algebraic closures does not change them. This proves transfer for the layout. The same bound covers all finitely many layouts, so it also covers their disjunction, exactly the `Computes` test.

**Exact exceptional-prime check.** For the layout \((x+c)^2\) targeting \(x^2+1\), the equations are \(2c=0\) and \(c^2-1=0\). The integer identity
\[
c(2c)-2(c^2-1)=2
\]
rules out a solution in every characteristic other than two. In characteristic two, \(c=1\) works. Thus \(2\) is the only exceptional prime for this layout, not merely a possible divisor of a minor bound.

Height control cannot be dropped for arbitrary integer targets: with one gate, \(Nx\) for prime \(N\) is neither a variable nor a constant in characteristic zero, but is the constant zero in characteristic \(N\).

This establishes the fixed-budget transfer line by argument, not a Lean proof of either final theorem. It allows one sufficiently large prime to decide a specified characteristic-zero test, but gives no estimate on **which budgets succeed** as \(m\) varies. Neither `answer_P` nor `answer_notP` follows.
