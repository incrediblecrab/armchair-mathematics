REPORT:

**Conjecture 4 is false.** Take \(n=5\), \(\sigma=1\), \(\tau=3/2\), and the dominance cover \(\lambda=(3,2)\succ\mu=(3,1,1)\), padding both with zeros. Write \(S_\rho=s_\rho/s_\rho(\mathbf1_5)\) and \(D(t)=J_\lambda(t)-J_\mu(t)\) for the normalized Jack difference. The following degree-five functional is nonnegative on the entire degree-five Schur semiring, but gives **\(L(D(3/2))=-1/4522\)**:
\[
\begin{array}{c|rrrrrrr}
\rho &(5)&(4,1)&(3,2)&(3,1,1)&(2,2,1)&(2,1,1,1)&(1^5)\\ \hline
L(S_\rho)&4&2&1&1&1&1&0
\end{array}
\]

**Target calculation.** Both normalized Jacks evaluate to \(1\) at \(\mathbf1_5\), and by triangularity neither has a Schur term indexed by \((5)\) or \((4,1)\). Hence \(L(D(t))=-[s_{(1^5)}]D(t)\). To extract that coefficient, specialize to \(\mathbf1_N\) and evaluate the resulting polynomial in \(N\) at \(-1\): every degree-five Schur vanishes there except \(s_{(1^5)}\), whose value is \(-1\). The paper’s principal specialization thus gives, with zero-based cell indices,
\[
[s_{(1^5)}]J_\rho(t)
=-\prod_{(i,j)\in\rho}\frac{j+(-1-i)t}{j+(5-i)t}.
\]
At \(t=3/2\) the coefficients for \(\lambda,\mu\) are respectively \(-1/11305\) and \(-1/3230\). In fact,
\[
L(D(t))=\frac{(t-2)(t-1)(t+1)}
 {5(4t+1)(5t+1)(5t+2)}<0\qquad(1<t<2).
\]
Thus \(D(1)=S_{32}-S_{311}\) lies on the supporting face, and \(L(D'(1))=-1/525\); scaling \(L\) by \(525\) gives the requested derivative normalization.

**Semiring certificate.** I enumerated all unordered degree-five products of normalized Schurs and normalized Schur cover differences. These suffice: every dominance difference telescopes into covers, and homogeneity lets us project any representation onto degree five. The exact minima on the products were:
\[
\begin{array}{c|r|c}
\text{factor degrees}&\text{products}&\min L\\ \hline
5&13&0\\
4+1&9&0\\
3+2&15&1/100\\
3+1+1&5&57/250\\
2+2+1&6&607/4500\\
2+1+1+1&3&477/1250\\
1+1+1+1+1&1&4398/3125
\end{array}
\]

The table can be rebuilt without Jack software. For a degree-\(r\) factor \(f\), track
\[
(z,a,b,c)=\bigl(f(\mathbf1_5),[x_1^r]f,[x_1^{r-1}x_2]f,[s_{(1^r)}]f\bigr).
\]
For \(S_\rho\), the tuple is
\[
\left(1,\frac{\mathbf1_{\rho=(r)}}h,\,
\frac{\mathbf1_{\rho\in\{(r),(r-1,1)\}}}h,\,
\frac{\mathbf1_{\rho=(1^r)}}h\right),\qquad h=s_\rho(\mathbf1_5).
\]
Subtract tuples for cover differences. Multiply tuples by
\[
(z,a,b,c)(Z,A,B,C)=(zZ,aA,bA+aB,cC);
\]
the column coordinate multiplies by the same \(N=-1\) specialization. In degree five, apply \(L=z+154a+224b-c\). This checks all 52 product inequalities, including products of multiple differences.

The proposed \(n=3\) starting cases did not separate: all 40 covers in degrees \(6\)–\(9\), including the four specified, had exact certificates \(D'(1)+aD(1)\in JS^1\) with \(a\ge0\). The same held for all 72 covers tested at \(n=4\) in degrees \(4\)–\(9\). The supporting-face hypothesis succeeds at \(n=5\), already in degree five.
