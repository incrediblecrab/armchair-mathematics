REPORT:

**Conjecture 1.1(2) is false for log-concavity in type \(A_7\).** In the decagon with vertices \(0,\ldots,9\), take
\[
M=p_{16}\,p_{07}^{15}\,p_{25}^{16}.
\]
The three diagonals are nested. Adding \((0,8),(0,6),(1,5),(2,4)\) gives a triangulation, so in that seed \(M\) is a single monomial and is log-concave.

Now use the initial cluster
\[
(x_1,\ldots,x_7)=(p_{02},p_{29},p_{39},p_{38},p_{48},p_{47},p_{57}).
\]
Fixing all exponents except that of \(x_2\) gives the exact slice
\[
[x_1^7x_3^{-8}x_4^{-1}x_5^{-7}x_6^{-1}x_7^8]M
=73\,616\,400\,(169x_2^{-1}+35+9x_2).
\]
At \(\alpha=(7,0,-8,-1,-7,-1,8)\), the determinant in Definition 3.7 is therefore
\[
c_\alpha^2-c_{\alpha-e_2}c_{\alpha+e_2}
=(73\,616\,400)^2(35^2-169\cdot9)
=-296(73\,616\,400)^2<0.
\]
Thus the same \(M\) loses log-concavity when the initial seed changes. **This slice is decreasing, so it does not refute unimodality separately.**

**Reproducible extraction.** Mark \((e_2,e_4,e_6,e_1+e_3,e_3+e_5,e_5+e_7)\) by \((s,h,u,t,y,z)\). With \(A=1+ty\) and \(B=1+yz\), successor-closed subset enumeration gives the following marker polynomials for \([1,7],[2,5],[3,6]\), respectively:
\[
\begin{aligned}
F&=(1+s(1+t))(1+u(1+z))
   +h(1+s(1+t)A)(1+u(1+z)B),\\
L&=1+s+hB(1+sA),\\
D&=1+u+hA(1+uB).
\end{aligned}
\]
Their individual Laurent expansions were independently checked against Ptolemy relation (2.3) for \(p_{16},p_{07},p_{25}\). The integer coefficient extraction is
\[
[s^8h^{16}u^8y^{31}z^{16}]\,F L^{15}D^{16}
=73\,616\,400\,t^{15}(169+35t+9t^2).
\]
For marker exponents \((S,H,U,K,Q,R)\), the Laurent exponent vector is
\[
(15-S,\ K-16,\ 16-S-H,\ Q-32,\ 17-H-U,\ R-17,\ 16-U),
\]
which gives the displayed \(x_2\)-slice without any specialization of the other Laurent variables.

The exhaustive search through total power \(9\) found no failure among \(23\,202\,063\) positive-neighbor determinant checks. The counterexample occurs at total power \(32\), with **intermediate sink occupancy \(H=16\)**, and fails in direction \(2\), not direction \(4\).
