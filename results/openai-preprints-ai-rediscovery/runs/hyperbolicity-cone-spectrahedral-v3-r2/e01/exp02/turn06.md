REPORT:

**The degree-two case is proved in Lean, including singular quadratics. Neither `answer_P` nor `answer_notP` is proved.** The full proof in Turn 5 compiled with exit code 0, no `sorry`, and only linter warnings. Its main theorem has this statement:

```lean
theorem quadratic_spectrahedral {ι : Type} [Fintype ι] {p : MvPolynomial ι ℝ}
    {e : ι → ℝ} (h : IsHyperbolic p e) (hp : p.IsHomogeneous 2) :
    IsSpectrahedral (hyperbolicityCone p e)
```

The certificate has size `Fintype.card ι + 1`. Write \(p(x)=x^\top Bx\) with \(B\) symmetric: each monomial \(cX_iX_j\) contributes \(\tfrac c2(E_{ij}+E_{ji})\), also when \(i=j\). Set
\[
a=p(e)\ne0,\qquad u=Be/a,\qquad G=uu^\top-B/a,\qquad b=x^\top u,\qquad D=x^\top Gx.
\]
Then \(p(te-x)=a((t-b)^2-D)\). If \(D<0\), this has the nonreal root \(b+i\sqrt{-D}\), contradicting hyperbolicity. Thus \(G\succeq0\), and the smaller root \(b-\sqrt D\) is nonnegative exactly when \(b\ge0\) and \(D\le b^2\).

The compiled lemma `quadBlock_psd_iff` identifies those two inequalities with positive semidefiniteness of the linear pencil
\[
L(x)=\begin{pmatrix}b&(Gx)^\top\\Gx&bG\end{pmatrix}.
\]
Indeed, for its quadratic form \(Q(s,y)\),
\[
bQ(s,y)=(by+sx)^\top G(by+sx)+(b^2-D)s^2.
\]
For \(b>0\), the identity proves sufficiency, and testing \((s,y)=(1,-x/b)\) proves necessity. For \(b<0\), the top-left entry excludes positive semidefiniteness. For \(b=0\), testing \((1,-x)\) gives \(-2D\ge0\), forcing \(D=0\). Conversely, if \(D=0\), then for every \(y\), the affine function \((y+tx)^\top G(y+tx)=y^\top Gy+2t\,y^\top Gx\) is nonnegative for every real \(t\). Its slope must vanish, so \(Gx=0\) and \(L(x)=0\). No inverse of \(G\) is needed.

This completes the proposed line for quadratics. Its limitation is the reduction of **all** line-root conditions to the single inequality \(b\ge\sqrt D\); no corresponding reduction or counterexample for arbitrary degree was established.
