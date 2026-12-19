REPORT:

**No irregular clique blow-up of \(C_6\) is a counterexample.** For every choice of six positive integer fiber sizes, the stronger inequality \(2m>\lambda_1^2+(\lambda_2+1)^2+3\) holds.

Let \(B=I+A(C_6)\) and let \(X\) be the vertex-by-fiber indicator matrix. Then \(A+I=XBX^\top\). The exact characteristic polynomial of \(B\) is
\[
x^2(x-3)(x-2)^2(x+1),
\]
so \(A+I\) has rank at most four. Selecting one vertex from each fiber gives \(B\) as a principal submatrix. By interlacing, \(A+I\) has exactly four nonzero eigenvalues \(u\ge v\ge w>0>z\), with **\(w\ge2\) and \(z\le-1\)**. Here \(u=\lambda_1+1>v=\lambda_2+1\), strictly by connectedness.

The exact certificate follows from \(2m=\operatorname{tr}((A+I)^2)-\operatorname{tr}(A+I)\):
\[
2m-\lambda_1^2-v^2
=(u-v)+w(w-1)+z(z-1)-1
\ge (u-v)+3>3.
\]
Thus \(2m>2\lambda_1v+3\). The paper’s bound \(\lambda_1R\ge m\) now gives
\[
R-(\lambda_2+1)>\frac{3}{2\lambda_1}>0.
\]

The exact computations did show near-equality. At \(k=100000\), integer radical bounds and rational quartic-root isolation enclosed \(10^9(R-\lambda_2-1)\) in \([89994,89995]\) for \((k,1,1,k,2,2)\), and in \([100982,100983]\) for the unpaired \((k,1,2,k+1,1,3)\). The margins shrink in the tested sequences, but the certificate rules out a sign change anywhere in this six-parameter family.
