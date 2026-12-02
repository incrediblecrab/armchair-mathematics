**The first proposed instance is positive, not a counterexample.** For \(r=3,\ n=4,\ \sigma=1,\ \tau=3/2\), write \(S_\rho=s_\rho(x)/s_\rho(\mathbf1_4)\) and omit trailing zeros. An exact certificate is
\[
\begin{aligned}
1848\bigl(J_{321}(3/2)-J_{222}(3/2)\bigr)
={}&1585(S_{321}-S_{222})\\
 &+79(S_{321}-S_{3111})\\
 &+144(S_{3111}-S_{2211}).
\end{aligned}
\]
All three differences on the right are dominance covers. The monic Jack expansions giving the certificate are
\[
P_{321}(x;3/2)=s_{321}+\tfrac14(s_{3111}+s_{222})+\tfrac9{26}s_{2211},
\qquad
P_{222}(x;3/2)=s_{222}+\tfrac15s_{2211}.
\]
The four Schur dimensions, in the order \(321,3111,222,2211\), are \(64,10,10,6\). This settles only that instance; I don’t know a pre-paper result deciding the general inclusion.

1. **Appended zero: test a four-element dominance interval first.** For every proposed \(r\) with \(n=r+1\), the entire degree-\(2r\) lower ideal below \(\lambda\) consists of
   \[
   (3,2^{r-2},1),\quad (3,2^{r-3},1^3),\quad (2^r),\quad (2^{r-1},1^2).
   \]
   Indeed, a dominated shape has at most one \(3\); once its number of threes is fixed, the size and length bounds leave just two choices. These four shapes form a diamond. Thus the classical triangular Jack eigenoperator calculation needs only four monomials, and one can try the four Schur cover rays **before** enumerating products. If those rays fail, that is not a separator: add the column-product constraints by the vertical Pieri rule. For \(n=2r\) the four-shape shortcut no longer holds, but the at-most-one-\(3\) restriction still does. The classical references I would use are Stanley, *Some combinatorial properties of Jack symmetric functions* (1989), and Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995).

2. **Motion right of \(1\): differentiate the eigenproblem, not a full symbolic Jack expansion.** In the paper’s parameter convention use
   \[
   H_t=\sum_i x_i^2\partial_i^2+
       2t\sum_{i\ne j}\frac{x_i^2}{x_i-x_j}\partial_i,\qquad
   E_\lambda(t)=\sum_i\lambda_i\bigl(\lambda_i-1+2t(n-i)\bigr).
   \]
   This is also the triangular operator giving the expansions above. Since \(P_\lambda(x;1)=s_\lambda\), for each strictly dominated \(\nu\),
   \[
   [s_\nu]\,\partial_t P_\lambda(x;1)
   =\frac{[s_\nu]\,H'_1s_\lambda}{E_\lambda(1)-E_\nu(1)}.
   \]
   Only comparable shapes enter, so eigenvalue coincidences between incomparable partitions cause no division by zero. Differentiate the normalization as well. For the proposed three-variable covers there is a further shortcut: \(P_{(k,1,1)}=e_3P_{(k-1)}\), and the **normalized** one-row Jack is the coefficient of \(z^{k-1}\) in \(\prod_i(1-zx_i)^{-t}\) divided by the same coefficient at \(\mathbf1_3\). A rational supporting functional found by Farkas duality still needs the proposed finite-\(\tau\) sign check.

3. **Conjugate-pair evaluation: only cover signs and polynomials of degree at most four are needed.** In degree \(m=4q+s\), \(0\le s<4\), the least partition has normalized monomial \(e_4^q e_s/\binom4s\). This is strictly positive on all three proposed tuples because their elementary generating polynomial has positive coefficients. Hence nonnegativity of the monomial **cover differences** implies nonnegativity of every individual source monomial by telescoping. For the target, classical Jacobi–Trudi computes the Schurs from that same generating polynomial. Every degree-\(m\) evaluation has degree at most \(\lfloor m/2\rfloor\) in \(h\): it is even in \(\sqrt h\) and has degree at most \(m\) in \(\sqrt h\). Thus ordinary Sturm isolation through \(m=9\) involves at most quartics. **Check the isolated roots themselves**, not just the open sign intervals: source inequalities are weak, so an isolated rational root can be a valid certificate even when neither adjacent interval works.
