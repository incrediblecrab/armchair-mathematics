**The column hook is not a counterexample:** for every \(\mu\vdash n\) and \(m=-k>0\), Macdonald’s evaluation formula gives the exact certificate
\[
C_{(1^n)}(q;m)=\prod_{(i,j)\in\mu}[mi+j-1]_q\in\mathbb Z_{\ge0}[q].
\]
I don’t know a counterexample from the literature. Three classical constructions give targeted tests of the remaining components without assuming Wilson’s conjecture.

1. **Jack zeros: use Knop–Sahi’s tableau formula directly.** In the integral Jack normalization, the Jack limit and polynomial continuation give
   \[
   C_\lambda(1;m)=m^n[s_\lambda]J_\mu^{(-1/m)}.
   \]
   Knop and Sahi’s *A recursion and a combinatorial formula for Jack polynomials* gives the integral Jack polynomial with weights polynomial in the parameter. Thus one can substitute \(-1\) or \(-1/2\) directly, even where the *monic* Jack normalization has a pole. To extract the Schur coefficient from their monomial formula, take \(N=\ell(\lambda)\), \(\delta=(N-1,\ldots,0)\), and extract \(x^{\lambda+\delta}\) after multiplying by \(\prod_{i<j}(x_i-x_j)\). This avoids interpolation for both proposed \((4^r,1^3)\) shapes.

2. **Five variables: rectangle complementation tests individual coefficients, not just the residual.** Put \(d=r+3\) and \(\nu^\square=(d-\nu_5,\ldots,d-\nu_1)\), padding with zeros. Finite-variable Macdonald orthogonality and triangularity give
   \[
   (x_1\cdots x_5)^d P_\nu(x_1^{-1},\ldots,x_5^{-1};q,t)=P_{\nu^\square}(x_1,\ldots,x_5;q,t).
   \]
   The same identity holds for Schur functions. Here \(\mu^\square=(r+3,3,2,1)\), so \([s_\lambda]P_\mu=[s_{\lambda^\square}]P_{(r+3,3,2,1)}\) in five variables. The length-five targets are exactly those with \(\lambda^\square_1<d\). This reduces degrees \(18,22,26\) to \(12,13,14\), respectively. Multiply by **the original \(\mu\)’s** integral factor and cancel before specializing \(t=q^{-m}\).

3. **All hooks: use Haglund–Haiman–Loehr’s signed-alphabet formula as an alternative to inverse Pieri.** With the proposed shift, the definition of the modified Macdonald polynomial gives the plethystic identity
   \[
   F_m[X]=\frac{\widetilde H_\mu[(q^m-1)X;q,q^m]}{(q-1)^n}.
   \]
   Thus \(X=1-z\) needs only two positive letters \(q^m,z\) and two negative letters \(1,q^mz\). The signed-filling formula computes the numerator without singular Pieri coefficients. Dividing by \((q-1)^n(1-z)\) gives exactly \(\sum_{b=0}^{n-1}(-z)^b C_{(n-b,1^b)}(q;m)\). The same identity at \(q=2\), with \(X\) left as variables, supplies the nonzero-value test for any Jack zero in the first search.

For the column certificate, take the plethystic alphabet \(X=-1\): only \(s_{(1^n)}\) survives, with value \((-1)^n\). The numerator becomes \(\widetilde H_\mu[1-q^m;q,q^m]=\prod_{(i,j)\in\mu}(1-q^{mi+j-1})\), yielding the displayed product. This clears that hook in every proposed family; it does not decide the other hooks or the conjecture.
