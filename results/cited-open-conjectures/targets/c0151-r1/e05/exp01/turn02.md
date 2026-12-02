REPORT:

**The triangle-quotient hypothesis is false.** The graph \(G=K_3\times K_{10}\) passes both filters, but every triangle has \(s^-(Q)<d-4/9\). It is **not** a counterexample to (3): its full spectrum gives \(s^+(A)=342<400\).

To rebuild \(G\), take vertices \((i,j)\in[3]\times[10]\), adjacent exactly when they differ in both coordinates. A clique uses distinct rows and columns, so \(\omega=3\). The graph has \(n=30\), degree \(18\), and \(10\cdot9\cdot8=720\) triangles. Hence
\[
d=\frac35,\qquad t=\frac4{25},\qquad h=d-\frac49=\frac7{45}.
\]
The strict triangle-density filter holds because \(d^3-t=7/125>0\) and
\[
h^3-(d^3-t)^2=\frac{7154}{11390625}>0.
\]

**One quotient checks every triangle:** row and column permutations take any triangle to \(T=\{(1,1),(2,2),(3,3)\}\). Order its neighborhood types as the three singletons, followed by their respective complements in \(T\). The cell sizes are \((2,2,2,8,8,8)\). Writing \(J\) for the \(3\times3\) all-ones matrix and \(C=(9I+7J)/2\), the matrix of average neighbor counts, similar to \(30Q\), is
\[
L=\begin{pmatrix}J&C\\ C/4&(57/8)(J-I)\end{pmatrix}.
\]
Its characteristic polynomial is
\[
\det(xI-L)=\frac{(x-18)(4x+3)(16x^2+114x-81)^2}{1024}.
\]
The quadratic’s negative root lies strictly between \(-8\) and \(0\) (its values there are \(31\) and \(-81\)). That root occurs twice; the only other negative eigenvalue is \(-3/4\). Thus every triangle fails, with the exact certificate
\[
900\,s^-(Q)<2\cdot8^2+(3/4)^2=\frac{2057}{16}<140=900h.
\]

The full adjacency matrix is \(A(K_3)\otimes A(K_{10})\), with eigenvalues \(18,1,-9,-2\) of multiplicities \(1,18,2,9\), respectively. Thus (3) holds strictly: \(\sqrt{s^+}=\sqrt{18^2+18}<20=n(1-1/\omega)\).

In contrast, the eight-cell obstruction had **7 of 9** qualifying triangle types. The concentrated \(KG(7,2)\) blow-ups with matching weights \((40,40,40)\) and \((60,48,36)\), all other weights one, passed both filters and had **31 of 105** and **87 of 105** qualifying types. The product graph shows why those successes do not generalize: compression can discard too much negative spectral energy for *every* triangle, even when (3) has slack.
