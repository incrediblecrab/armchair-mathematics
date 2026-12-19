REPORT:

**Both cyclic proposals are ruled out as counterexamples.** For every \(t\ge2\), the five-periodic family and every nonconstant binary-shift lift satisfy (3) strictly. Constant binary shifts give equality. This does not decide (3) for arbitrary graphs.

**Five-periodic cells.** Let \(W\) be the sum of the five cell sizes, so \(n=tW\). The constant Fourier mode contributes \((t-1)^2W^2\) to \(s^+\). On each nonconstant mode the adjacency block is \(-H\); exact symbolic multiplication gives \(\operatorname{tr}H=W\) and \(\operatorname{tr}(H^2)=W^2\). If the negative eigenvalues of \(H\) have squared sum \(N>0\), its at most four positive eigenvalues have sum at least \(W+\sqrt N\). Cauchy–Schwarz gives \((W+\sqrt N)^2\le4(W^2-N)\), hence \(N\le9W^2/25\). A clique selects cyclic positions spaced at least three apart, so \(\omega=\lfloor5t/3\rfloor\ge3t/2\). The normalized squared gap therefore satisfies
\[
\frac{n^2(1-1/\omega)^2-s^+}{W^2}
\ge (t-\tfrac23)^2-(t-1)^2-\tfrac9{25}(t-1)
=\frac{69t-44}{225}>0.
\]

**Binary shifts.** Write \(b=p+q\), so \(n=tb\). Each nonconstant adjacency block is its off-diagonal part minus \(\operatorname{diag}(J_p,J_q)\). By eigenvalue monotonicity, its positive squared energy is at most that of the off-diagonal part: \(\|C\|_F^2=pq\le b^2/4\). A mixed row or column gives three types whose triangle has net shift \(\pm1\), so their uncomplemented lift is a single \(C_{3t}\). Its independent set gives \(\omega\ge\lfloor3t/2\rfloor\ge4t/3\). Including the constant mode gives
\[
\frac{n^2(1-1/\omega)^2-s^+}{b^2}
\ge (t-\tfrac34)^2-(t-1)^2-\tfrac14(t-1)
=\frac{4t-3}{16}>0.
\]
For a constant shift, relabeling the layers gives a complete \(t\)-partite graph with parts of size \(b\), so \(\sqrt{s^+}=b(t-1)=n(1-1/\omega)\).

Direct adjacency-matrix checks at \(t=2\) gave \(s^+=37-4\sqrt5<400/9\) for the complement of \(C_{10}^2\), and \(s^+=10<16\) for the binary shift row \([0,1]\); both graphs have \(\omega=3\).
