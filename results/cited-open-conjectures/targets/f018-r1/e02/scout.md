**The most useful pre-existing construction is the snake-graph expansion of Musiker, Schiffler and Williams, *Positivity for cluster algebras from surfaces* (2011).** It applies to all three proposed seeds, including the cyclic \(A_6\) seed. Combined with Fomin and Zelevinsky’s *Cluster algebras IV: Coefficients* (2007), it gives an exact way to test a Laurent-coordinate row without expanding unrelated rows. I do not know a published result that settles either target rank, and I have no verified negative minor in \(A_4\) or \(A_6\).

For a target cluster monomial, let \(F=\prod_\gamma F_\gamma^{m_\gamma}\) be the product of its principal-coefficient \(F\)-polynomials, computed by snake-graph matchings, and let \(g\) be its total \(g\)-vector. A height vector \(h\) contributes to Laurent exponent \(g+Bh\). **In both target ranks, \(B\) is unimodular:** an even path exchange matrix has determinant one by expansion at an endpoint, and mutation preserves the determinant. Thus, writing \(c(h)=[y^h]F\) and \(d=B^{-1}e_j\), the exact triple is
\[
\bigl(c(h-d),\,c(h),\,c(h+d)\bigr).
\]
There is no sum over height vectors mapping to the same exponent. To include zero centers, enumerate pairs of supported endpoints separated by \(2d\), not just supported centers.

1. **\(A_6\), new ear: isolate the remaining mixture.** The polygon model and Ptolemy relations are in Fomin and Zelevinsky, *Cluster algebras II: Finite type classification* (2003). Applying them to the proposed family, the scalar polynomial in the fixed-\(f\) slice simplifies, for \(1\le i\le k\), to
   \[
   [z^i](1+z)(1+e+z)^k
   =(1+e)^{k-i}\left(\binom{k+1}{i}+\binom{k}{i-1}e\right).
   \]
   In particular, **\(i=k\) is the cleanest first test**: the \(f^0\) slice is exactly \(e^{-k-1}st^k p_{35}^m((k+1)+ke)\). Each \(p_{14}\)-row is therefore a weighted sum of just two adjacent \(e\)-layers of the same base polynomial. This isolates the proposed mixing mechanism without setting \(f=1\). That specialization sums different \(f\)-layers and is valid as an \(A_5\) control, not as an \(A_6\) certificate.

2. **\(A_6\), central triangle: the three neighbor shifts are explicit.** In the given order \((03,36,06\mid02,35,68)\), choose the overall exchange-matrix sign so that
   \[
   B=\begin{pmatrix}C&I\\-I&0\end{pmatrix},
   \qquad C=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
   \]
   Then \(B^{-1}e_{02}=(-1,0,0\mid0,-1,1)\); the other two outer shifts are its cyclic rotations. Reversing the sign just swaps endpoints. In the MSW expansion each outer-crossing arc meets its marked diagonal once, so its \(F\)-polynomial is \(A_r+w_rD_r\). At outer heights \(u=(u_1,u_2,u_3)\), the **entire** central layer is
   \[
   F_{25}F_{58}^{\,2}F_{28}^{\,3}
   \prod_{r=1}^3 \binom m{u_r} A_r^{m-u_r}D_r^{u_r}.
   \]
   For the \(02\) test, compare layers \(u\pm(0,-1,1)\), shifting the first central height by \(\mp1\) at the same time. Comparing identical central heights across those layers would test a different inequality.

3. **\(A_4\), alternating path: use thin interval representations.** Caldero and Chapoton, *Cluster algebras as Hall algebras of quiver representations* (2006), give a particularly simple model here. On a type-\(A\) interval with one-dimensional spaces and nonzero internal maps, a subrepresentation is a successor-closed subset: for each allowed dimension vector there is exactly one choice. This gives an independent enumerator for **all four exponents**, not just the proposed parameters. Mark the source bits at \(16,25\) by \(x,y\) and the moving bits at \(15,24\) by \(z,w\). Use complemented bits if needed so a moving bit requires its adjacent source bits. The four-factor enumerator is
   \[
   \begin{aligned}
   &\bigl(1+x+y(1+w)+xy(1+z)(1+w)\bigr)^a\\[-2pt]
   {}\cdot{}&\bigl(1+x+y+xy(1+z)\bigr)^b
   \bigl(1+y(1+w)\bigr)^c
   \bigl(1+y(1+z)\bigr)^d .
   \end{aligned}
   \]
   For example, on a \(p_{03}\) copy with only source \(25\) selected, \(24\) is free but \(15\) is forbidden, giving \(y(1+w)\). At fixed \(x,y\) degrees the \(p_{16}\) triples are exactly the consecutive entries along \((\Delta\deg z,\Delta\deg w)=(1,-1)\). If complemented bits were used, convert their totals back to ordinary heights before reporting \(g+Bh\).

These reductions are deductions from the cited constructions, not published log-concavity claims. In particular, log-concavity of each conditional binomial row does not establish log-concavity of their sum; the fixed-coordinate integer triple remains the decisive test.
