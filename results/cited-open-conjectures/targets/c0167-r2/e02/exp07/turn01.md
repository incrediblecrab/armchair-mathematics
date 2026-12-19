REPORT:

**The four-exception cube family contains no counterexample.** For every admissible \((k,a,b)\), put \(d=k-1\) and \(r=(b-a)/d\). The exact separation is
\[
\lambda_2\le d-2r<R-1.
\]
Consequently \(B-(R-1)I\) has exactly one positive and seven negative eigenvalues, with no zero eigenvalue.

**Randić certificate.** The singleton pairs \(P=\{001,010\}\) and \(Q=\{101,110\}\) have degrees \(p=d(1+r)\) and \(q=d(1-r)\), respectively. The remaining vertices form two anticomplete copies of \(K_{k-2}\) and have degree \(d\). Write \(x=d^{-1/2}-p^{-1/2}>0\) and \(y=q^{-1/2}-d^{-1/2}>0\). Counting the edges between degree classes gives
\[
\begin{aligned}
D=k-R
&=(p-1)x^2+(q-1)y^2+(x+y)^2\\
&=px^2+qy^2+2xy\\
&<(\sqrt p\,x+\sqrt q\,y)^2
=2-2\sqrt{1-r^2}<2r .
\end{aligned}
\]
The last inequality uses \(0<r<1\). Thus \(R-1>d-2r=:t\).

**Spectral certificate.** Swapping the last two cube bits fixes the clique vertices pointwise and exchanges the vertices within each singleton pair. The antisymmetric block has eigenvalues \(\pm1\), from the matching between \(P\) and \(Q\). In the symmetric block, deleting \(P\) removes only **one** coordinate, so interlacing gives \(\lambda_2\le t\) if \(\rho(G-P)\le t\), since \(t>1\).

To verify that bound, assign weight \(1\) to each clique vertex and \(q/d\) to each vertex of \(Q\). At a clique vertex the sum of neighboring weights is at most \(k-3+2q/d=t\). At a vertex of \(Q\) it is \(q-1\), and
\[
t(q/d)-(q-1)=1-2r(1-r)>0.
\]
This positive weight vector certifies \(\rho(G-P)\le t\). The Perron eigenvalue is at least the average degree \(d>R-1\), giving the claimed quotient inertia.

At the proposed extreme \(a=1,\ b=k-3\), one has \(q=3\) and \(D\to4-2\sqrt2>1\). But the two induced cliques and the spectral certificate give \(k-3\le\lambda_2\le k-3+6/d\). Hence the actual margin tends to **\(2\sqrt2-2>0\)**. The limiting deficit is real, but it does not refute the conjecture.
