REPORT:

**No counterexample: the proposed divisor-obstructed family always contains an \(n\)-point zero sum.** This rules out the hypothesis for every odd composite \(n\), not just the sizes searched. It does not settle the conjecture for other sets.

Let \(g=\gcd(n,u_0,u_1)\) and \(m=n/g\). The nontrivial common divisor gives \(g\ge3\), and squarefreeness gives \(u_0,u_1\ne0\bmod n\), so \(m\ge3\). Take \(R=(n-g)/2\) points from the two right runs. Write \(k_i\) for the four run counts and \(q_i\) for their local index sums, starting at index zero. Prescribe
\[
(q_0,q_1,q_2,q_3)\equiv(-hR,0,0,0)\pmod n.
\]
Then the horizontal sum vanishes, and the height sum reduces to \(Rb+u_0k_1+u_1k_3\), independently of every slope.

**General case.** If \((g-2)(m-1)\ge14\), then \(R-6\ge m\). Restrict each count in a run of length \(c\) to \(3\le k\le c-3\). With \(k_0+k_1=n-R\) and \(k_2+k_3=R\), this leaves \(R-6\) consecutive choices for \(k_1\) and, independently, \(R-5\) for \(k_3\). Both cover every residue modulo \(m\). Since \(g\mid R\) and \(\gcd(u_0/g,u_1/g,m)=1\), we can choose them to make the height sum zero modulo \(n\). The prescribed index sums are attainable: the \(k\)-index sums fill the integer interval starting at \(\binom{k}{2}\) of width \(k(c-k)\ge3(h-3)\ge n-1\). Squarefreeness makes these selections \(n\) distinct points.

**Finite exceptions.** For each remaining \((n,g)\ne(9,3)\), I used the same \(R\) and tested each prescribed residue \(q\) exactly by
\[
0\le k\le c,\qquad (q-\tbinom{k}{2})\bmod n\le k(c-k).
\]
For \((15,3),(15,5),(21,3),(21,7),(25,5),(27,3),(33,3),(39,3)\), the feasible counts attained **all \(m\) height residues after division by \(g\)** for every normalized offset pair. As a concrete certificate at the general-case boundary, \(n=45\) and \((u_0,u_1,t_0,t_1,b,s)=(9,15,15,9,1,3)\) admit counts \((18,6,17,4)\) with index sums \((168,45,180,45)\); the selected points have coordinate sums \((900,585)=45(20,13)\).

At \(n=9\), direct subset enumeration covered all **324** squarefree parameter tuples. Of these, **216** had the stated obstruction to one-per-column selections. Each obstructed tuple nevertheless had **252–302** nine-point zero-sum subsets, and in every case the minimum number of doubled columns in a witness was exactly **two**. The obstruction excludes transversals, not zero sums.
