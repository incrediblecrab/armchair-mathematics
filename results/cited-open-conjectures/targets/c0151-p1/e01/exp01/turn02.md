REPORT:

**No counterexample exists in the proposed family.** The exact search checked 1,980 parameter tuples: the deletion test ruled out 1,400, and rational root isolation ruled out the remaining 580. Among those 580, the largest certified upper endpoint for \(r^2s^+/((r-1)^2n^2)\) was \(1610831035613/2222548777800<29/40\), at the symmetric choice \(r=3,\ (a,b,c)=(6,5,1)\).

**An exact certificate covers all positive integer weights, not just the search grid.** Let \(r\ge3\), let \(t\) be the smallest cell size, and put \(U=n-(2r+1)t\). The clique number is \(r\): the core attains it, a clique avoiding \(Z\) uses at most one vertex per \(X_i\cup Y_i\), and a clique meeting \(Z\) has size at most two.

Write \(q=(r-1)/r\). Deleting any one cell leaves an \(r\)-colorable graph \(H\). If \(Z\) is deleted, color each pair \(X_i,Y_i\) by \(i\). If \(Y_j\) is deleted, the same coloring frees color \(j\) for \(Z\). If \(X_j\) is deleted, give every shadow color \(j\) and \(Z\) any other color. Delete a smallest cell and let \(D\) be its common vertex degree. Interlacing gives \(s^-(G)\ge s^-(H)\), so the Ando–Lin bound \(s^+(H)\le q\,2m(H)\) yields
\[
s^+(G)\le q\,2m(G)+2tD/r.
\]

Now subtract \(t\) from *every* cell size. The residual graph has \(U\) vertices and an empty cell, so it is \(r\)-colorable and its doubled edge count is at most \(qU^2\). The unweighted base has maximum degree \(2(r-1)\) and doubled edge count \(3r^2-r\). Expanding the weighted edge count therefore gives
\[
2m(G)\le qU^2+4(r-1)tU+(3r^2-r)t^2.
\]
Substituting this and \(D\le n\) gives the exact margin
\[
(r-1)^2n^2-r^2s^+(G)
\ge [2r(r-3)+2]tU+[r^2(r^2-8)+1]t^2
\ge 2tU+10t^2>0.
\]

The bound can still be approached: with all core sizes \(L\) and all other sizes one, the core alone gives \(\sqrt{s^+}\ge(r-1)L\), so the normalized ratio tends to one from below. The \(r=2\) family is triangle-free and covered by the supplied theorem. This rules out the weighted Mycielski hypothesis, not counterexamples among graphs generally.
