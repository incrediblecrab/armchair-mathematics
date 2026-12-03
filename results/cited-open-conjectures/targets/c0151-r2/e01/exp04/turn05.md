REPORT:

No counterexample. The hub-density test certifies (3) for ordinary layers with \(r\ge3\) and paired shadows with \(r\ge4\). For paired \(r=3\), an explicit graph defeats the **density cutoff**, but not (3). The same two-block bound, applied to a label instead of the hub, settles that case too.

Write \(g=(r-1)/r\), \(d=2m/n^2\), and \(T=g(1-1/r^2)\). For \(y\le g^2\), the hub comparison matrix has determinant at \(g\) equal to \(z(g^2-y)\ge0\), certifying \(\sqrt{s^+}/n\le g\). For \(y>g^2\), exact expansion gives a gap of \(gz(1-y-z)\ge0\) between each proposed density expression and its endpoint chord. The endpoint bounds are \(g(1-y^2)\) and \(1/2\) for ordinary layers, and \(g-y^2/r\) and \(r/(r+2)\) for fully paired labels. Both endpoints are at most \(T\) in the stated ranges. With one unmatched label, using the smaller density loss \((r-1)y^2/r^2\) still passes for every \(r\ge4\). Ando–Lin then gives \(s^+/n^2\le rd/(r+1)\le rT/(r+1)=g^2\).

**Exact cutoff failure.** Start with a triangle \(v_1,v_2,v_3\), three independent shadow sets \(Y_i\) of size five, and an independent hub set of size seven. Join \(v_i\) to \(Y_j\) for \(i\ne j\), join \(Y_3\) to \(Y_1\cup Y_2\), and join every hub to every shadow. There are no other edges. This gives \((n,m,\omega)=(25,188,3)\), so \(d=376/625>16/27=T\). Yet exact root isolation of the seven-cell adjacency quotient gives two positive eigenvalues in \((1,2)\), one in \((15,16)\), and no others. Thus \(s^+<2\cdot2^2+16^2=264<2500/9\), the squared right-hand side of (3).

**Why the small ranks cannot hide a counterexample.** Retain the hub and two labels with no edges between their last-layer shadows. The retained graph is triangle-free: deleting the hub leaves a bipartite graph, and the hub neighborhood is independent. For a triangle-free graph, \(\operatorname{tr}A^3=0\) implies \(s^-\ge\lambda_1^2\), since the negative eigenvalue magnitudes have cube sum at least \(\lambda_1^3\). Hence \(s^+/n^2\le d-d^2\le1/4\).

Now restore one independent label at a time. If its mass is \(w\) and it brings the label count to \(r\), the inductive bound on the old block is \(a=\frac{r-2}{r-1}(1-w)\). The squared normalized Frobenius norm of the cut is at most \(w(1-w)\). The same two-block test therefore passes with determinant margin at least
\[
g(g-a)-w(1-w)=\left(w-\frac1r\right)^2\ge0.
\]
Thus every restored label preserves the required bound. Since the original \(K_r\) remains, this rules out the tested Mycielski variants as counterexamples, without assuming the conjecture for general graphs.
