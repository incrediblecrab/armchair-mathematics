REPORT:

**\(g(D(22,7))=26\).** A single weight word realizes all three required matrix types and yields a 26-cycle under equation (1). The simultaneous-type obstruction is therefore ruled out; this parameter is not a counterexample.

The exhaustive \(6+7\) join gave the following cumulative counts of ordered words with product one. Here \(\theta^2=3\).

| Last evaluation imposed | Surviving words |
|---|---:|
| None | 2,176,782,336 |
| \(2\) | 317,381,273 |
| \(3\) | 39,676,780 |
| \(1\) | 6,619,496 |
| \(\theta\) | 1,091,987 |
| \(1+\theta\) | 15,860 |
| \(1-\theta\) | 15,860 |

The conjugate evaluation removed no words, as expected. The six evaluation points have distinct squares, so each final word satisfies \(P_e=x^{13}\) identically: \((P_e-x^{13})/x\) has degree at most five in \(x^2\). The identity at \(x=2\) was included in the search but occurred in no final word.

One witness is \(e=(1,1,1,1,2,4,2,2,5,3,3,4,6)\). Direct cycle-matching enumeration gave coefficients \((1,0,0,0,0,0,0)\) in descending odd degrees. Its matrix products at \(x=1,2,3\), respectively, are
\[
\begin{pmatrix}6&3\\6&2\end{pmatrix},\qquad
\begin{pmatrix}5&6\\2&4\end{pmatrix},\qquad
\begin{pmatrix}5&5\\2&5\end{pmatrix}.
\]
All have determinant one. Their discriminants are \(4,0,5\) in \(\mathbb F_7\): split distinct, repeated and nonidentity, and nonsplit.

**Graph certificate.** Start at the all-zero edge and apply these coordinate-0 increments modulo 7, alternating left then right continuously across the semicolon:
\[
(1,1,1,1,1,4,4,1,4,6,2,6,5;\;
 4,2,4,2,4,1,2,2,2,5,1,5,6).
\]
At each move, hold the opposite endpoint fixed and solve (1) for coordinates \(2\) through \(22\) in order, copying \(l_2\) to \(l_1\) immediately on a left move and keeping \(r_1=0\). Both endpoints returned to zero. The 26 moved vertices were distinct with side labels, and all \(26\cdot21=546\) incidence residuals vanished, including on the closing edge. This certifies a 26-cycle; the paper’s lower bound \(22+4=26\) gives equality.
