REPORT:

No counterexample. Buryak’s formula gives the **coefficientwise upper bound**
\[
\nu_p(D_g)\le \left\lfloor\frac{2g}{p-1}\right\rfloor\qquad(p\ge5).
\]
The exact computation also gives individual descendants attaining the bound at both previously unresolved pairs:

| \((g,p)\) | Admissible intersection number \(I\) | Exact certificate |
|---|---|---|
| \((55,11)\) | \(\langle\tau_5^{11}\tau_{119}\rangle_{55}\) | \(11^{11}I\equiv10\pmod{11}\) |
| \((50,5)\) | \(\langle\tau_2^{25}\tau_{123}\rangle_{50}\) | \(5^{25}I\equiv2\pmod5\) |

Thus \(\nu_{11}(D_{55})=11\) and \(\nu_5(D_{50})=25\). More generally, an **excess** cannot falsify the conjecture; a **shortfall** elsewhere is not ruled out.

**Why the upper bound holds.** Write \(v_i=(a_i,x_i)\), \([u,v]=\det(u,v)\), and \(S=\sum x_i\). For \(n\ge2\), Buryak’s \(P_n\) is the sum over permutations fixing the first label of the following expression in the permuted order, with **no permutation factorial**:
\[
x_2\cdots x_{n-1}
\prod_{j=1}^{n-1}
\frac{\zeta([v_1+\cdots+v_j,v_{j+1}])}{[v_j,v_{j+1}]}.
\]
Let \(P_{n,R}\) select terms of total index \(R=\sum r_j\), where \([z^{2r+1}]\zeta(z)=1/(4^r(2r+1)!)\). Legendre’s formula gives \(\nu_p((2r+1)!)\le 2r/(p-1)\). Hence, for \(e_R=\lfloor2R/(p-1)\rfloor\) and \(H=\prod_{i<j}[v_i,v_j]\), the polynomial \(H p^{e_R}P_{n,R}\) has \(p\)-integral coefficients.

The determinant cancellation costs nothing. Over \(\mathbb Q\), \(P_{n,R}\) is polynomial: a first-edge pole cancels in \(\zeta(z)/z\); for any other edge, orders differing by swapping its adjacent labels have opposite residues. Indeed, on \([v_i,v_j]=0\) the two vectors are proportional, the two affected zeta arguments exchange, and the neighboring determinant factors balance the endpoint \(x\)-factors. These poles are at most simple. Since \(H\) is primitive, Gauss’s lemma now gives \(p^{e_R}P_{n,R}\in\mathbb Z_{(p)}[a,x]\).

The normalized Gaussian formula is \(e^{S^3/24}\mathcal W(P_n)/S\), less the unstable terms \(\delta_{n,1}/x_1^2+\delta_{n,2}/S\). Here \(\mathcal W\) kills odd powers and sends \(a_i^{2d}\) to \((-1)^d(2d-1)!!x_i^d\), independently for each \(i\). It introduces no denominators. The bidegree of \(P_{n,R}\) in \((a,x)\) is \((2R,n-2+2R)\), so exponential order \(k\) contributes to genus \(g=R+k\). Its additional \(p\)-cost is just \(\nu_p(k!)\), and
\[
e_R+\nu_p(k!)\le \left\lfloor\frac{2g}{p-1}\right\rfloor .
\]
This bounds the coefficients of \(S F_{g,n}\). The stable \(F_{g,n}\) is a polynomial by its definition as the descendant generating function, and \(S\) is primitive, so the same bound holds after division by \(S\).

At one mark \(P_1=1/x_1\), giving \(F_{g,1}=x_1^{3g-2}/(24^g g!)\). At two marks \(P_2=\zeta([v_1,v_2])/[v_1,v_2]\), with only the genus-zero \(1/S\) subtraction. Exact expansion gave \(\langle\tau_4\rangle_2=1/1152\), \(\langle\tau_2\tau_3\rangle_2=29/5760\), and the three-mark diagonal coefficients \(1,1/12,7/240\) in genera \(0,1,2\).

**How to reproduce the two certificates.** Using Liu–Xu Proposition 2.4, compute the entire univariate polynomial
\[
K_{g,m}(t)=12^g(2g+m)!(m+t)^2F_{g,m+1}(1^m,t).
\]
Set \(K_{0,0}=1\). For every other index put \(N=2g+m-1\), \(s=m+t\), and use
\[
K_{g,m}
=Ns^3K_{g-1,m}
+s\sum_{j=0}^{m-1}\sum_{h=0}^{g}
\binom mj\binom N{2h+j}K_{h,j}(t)K_{g-h,m-j-1}(1),
\]
omitting the first term for \(g=0\). Computing modulo \(121\) and \(78125\), respectively, and removing the known factorial prefactor gives
\[
11^{11}F_{55,12}(1^{11},t)\equiv10t^{119}\pmod{11},
\qquad
5^{25}F_{50,26}(1^{25},t)\equiv2t^{123}\pmod5.
\]
These are polynomial congruences, not point evaluations. Rotate the \(m\) ordinary marks: since \(m\) is a power of \(p\) and every scaled coefficient is \(p\)-integral by the upper bound, every nonfixed orbit contributes zero modulo \(p\). A fixed tuple has all ordinary exponents equal. The dimension condition forces that exponent to be \((174-119)/11=5\) in the first case and \((173-123)/25=2\) in the second, yielding exactly the individual residues in the table.
