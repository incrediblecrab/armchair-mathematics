REPORT:

**The labeled-monodromy hypothesis is ruled out for \(A_5\otimes D_4\).** After six black-then-white sweeps, the \(C\)-matrix reflects the \(A_5\) path. After twelve, the extended matrix is exactly \([B;I_{20}]\), without relabeling. This is its first labeled sweep return. By the seed-periodicity criterion, the return holds for unrestricted \(Y\)-seeds, not just those in the coefficient-free \(T\)-image.

**Off-image check.** Index vertices by \(4i+j\), with \(0\le i<5\) along \(A_5\), \(j=0\) the \(D_4\) center, and \(i+\mathbf1_{j\ne0}\) even for black vertices. The computed rank of \(B\) is 16. A positive integer vector satisfying \(BK=0\) is
\[
K=(1,1,1,1;\ 3,1,1,1;\ 2,2,2,2;\ 3,1,1,1;\ 1,1,1,1).
\]
Every seed in the monomial \(T\)-image satisfies \(y^K=1\), whereas \(y_0=(2,3,\ldots,21)\) gives \(y_0^K=137\bmod 1009\). Its independent rational \(Y\)-replay gave the same path reflection at sweep six and \(y_{12}=y_0\). Over all 240 mutations, the product of \(a(1+a)\) for the active values \(a\) was \(793\bmod 1009\), certifying no singular evaluation.

**Red-count check.** Of 512 integer \(T\)-labelings, 154 had a tie and were excluded. All **358 generic labelings gave 120 red and 120 blue** by (2.2). For example, in the vertex order above,
\[
\lambda=(-19,-2,-8,14;\ 22,24,-16,23;\ 5,8,-25,-10;\ 22,18,-3,21;\ -18,7,-9,-9)
\]
returned after twelve sweeps. Its minimum absolute gap over all 240 mutations was \(1\), and its red counts by sweep were \((6,12,8,15,5,14)\) twice. Thus the sweep counts vary, but the tested period totals agree with \(h_\Gamma n=6\cdot20\). No counterexample was found.
