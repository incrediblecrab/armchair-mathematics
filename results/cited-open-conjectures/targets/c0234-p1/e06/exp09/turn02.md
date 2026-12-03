REPORT:
**No counterexample.** The 12-letter substitution works for every monomial-trace seed over \(\mathbb F_4\), without a Möbius-orbit condition. Applied to the length-131 seed, it certifies **\(g(D(3140,4))=3144\)**.

Let \(t^2=t+1\), \(u=(1,t^2,t^2,1,t)\), and \(B(d)=(d,u,1,\operatorname{reverse}(u))\). Write \(P_d\) for the left-to-right product of \(S(c)=\left(\begin{smallmatrix}cX&1\\1&0\end{smallmatrix}\right)\) over \(c\in B(d)\). Exact polynomial multiplication gave \(P_0^2=I\) and \((P_0)_{21}=tX^{11}\). For \(Q=(e_1,P_0e_1)\), all four field elements satisfied
\[
P_dQ=Q\begin{pmatrix}dtX^{12}&1\\1&0\end{pmatrix}.
\]
Since \(\det Q=tX^{11}\ne0\), this is a common change of basis over \(\mathbb F_4(X)\): substitution sends any seed trace \(T(X)\) to \(T(tX^{12})\).

**Rebuildable certificate:** take 127 copies of \(1\) followed by \((t,t,t,t^2)\), and replace each letter \(d\) by \(B(d)\) to obtain \(W\). The untruncated seed and substituted traces were exactly \(t^2X^{131}\) and \(tX^{1572}\), respectively. The product for \(WW\) was \(I\bmod X^{1572}\).

Independently, starting at the zero edge, I used \(WW\) as alternating increments to \(l_0,r_0\) and checked equation (1) at every move. Both endpoints returned to zero, with **1,572 distinct vertices in each part**. This gives a 3,144-cycle, matching the paper’s lower bound \(3140+4\). The substitution therefore supports the conjecture at this parameter; it does not settle it generally.
