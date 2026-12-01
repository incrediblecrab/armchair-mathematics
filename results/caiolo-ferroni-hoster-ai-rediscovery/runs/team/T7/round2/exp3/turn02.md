REPORT:
**H3 is excluded for the entire unbounded family.** The rank-6 truncation of \(U_{2,a}\oplus U_{3,b}\oplus U_{3,c}\) has five distinct negative dual Chow zeros for every \(a\ge2,\ b,c\ge3\), including the boundary cases beyond the requested range. This supports Conjecture 7.3 without settling it for other matroids.

I computed \(G(t)=\gamma_0+\gamma_1t+\gamma_2t^2\) by the block-profile recursion of Propositions 4.6–4.7. Each block size enters a flag count only through the choice of its largest proper subset, so the multidegree bound \((1,2,2)\) makes the 18-point interpolation exact. Independent maximal-chain counts agreed at \((3,4,4),(4,5,6),(2,3,3)\).

**A single point separates the two roots throughout the family:** \(G(-1/4)<0\). For an exact certificate, put \(s=a-2,\ v=b-3,\ w=c-3\). Then
\[
-16G(-1/4)=\sum_{j,k=0}^2(A_{jk}+sB_{jk})\binom vj\binom wk,
\quad
A=\begin{pmatrix}1217&1330&468\\1330&1232&395\\468&395&119\end{pmatrix},
\quad
B=\begin{pmatrix}788&756&246\\756&597&172\\246&172&45\end{pmatrix}.
\]
Thus \(-16G(-1/4)\ge1217\). The shifted coefficient expansions also give \(\gamma_0\ge21\) and \(\gamma_2\ge1895\). Hence \(G\) has one root below \(-1/4\) and one in \((-1/4,0)\). Each lifts to two distinct negative reciprocal roots of \(H^*\) via \(x=t(1+x)^2\); the fifth root is \(-1\).

On the requested domain \(a\ge3,\ b,c\ge4\), all 75 coefficients of \(D=\gamma_1^2-4\gamma_0\gamma_2\) in the independent shifts \(a-3,b-4,c-4\) are strictly positive. Its unique global minimum is **\(18{,}998{,}308\) at \((3,4,4)\)**, where
\[
G(t)=156+4990t+9458t^2,\qquad
H^*(x)=156(1+x^5)+5770(x+x^4)+25988(x^2+x^3).
\]
Unequal block sizes do not approach failure even in relative terms: coefficient comparison gives \(D/\gamma_1^2\ge347/475\) throughout the requested domain.
