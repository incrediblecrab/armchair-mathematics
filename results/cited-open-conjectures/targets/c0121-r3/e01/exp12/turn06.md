REPORT:

**Conjecture 1.1(2) is false for log-concavity in type \(A_7\).** The nested family gives a counterexample at \((a,b)=(2,97)\). Three consecutive Laurent coefficients are proportional to \((157,17,2)\), and \(17^2=289<314=157\cdot2\). This does **not** refute seed independence of unimodality.

Label a decagon \(0,\ldots,9\) cyclically. Take the initial seed
\[
(x_1,\ldots,x_7)=(p_{19},p_{18},p_{28},p_{27},p_{37},p_{36},p_{46})
\]
and fix \(M=p_{05}^{\,2}p_{69}p_{13}^{\,97}\). Its three diagonals cross seed indices \([1,7],[2,5],[3,4]\), respectively, but do not cross one another. Thus they extend to a common triangulation. In that seed \(M\) is a single monomial, so every slice is log-concave and unimodal.

**Exact certificate.** In the displayed initial seed, take the slice with exponent vector \((-1,q,-77,-21,20,0,-1)\). Writing \(G=\binom{98}{77}\), its entire nonzero part is
\[
\begin{array}{c|rrrr}
q&74&75&76&77\\ \hline
a_q/G&142&157&17&2
\end{array}
\]
Hence Definition 3.7 fails at \(q=76\).

To reproduce the count, expand \(p_{05}^2p_{69}\) by Ptolemy relation (2.3), resolving crossed seed diagonals and setting boundary edges to \(1\). The same relation gives
\[
p_{13}=\frac1{x_3x_4}+\frac{x_5}{x_4}+\frac{x_2}{x_3}.
\]
For each base term \(c_\beta x^\beta\), retain it only if \(\beta_1=\beta_7=-1,\ \beta_6=0,\ \beta_5=\beta_3\). Set \(h=77+\beta_3,\ t=76-\beta_4\). When \(0\le t\le h\le97\), add \(c_\beta\binom{97}{h}\binom ht\) to \(a_{\beta_2+t}\). This Ptolemy computation independently reproduced the failure found by interval counting.

The zigzag family had no failure in directions \(2,4,6\) for \(1\le m\le9\) exhaustively, or in the sampled larger cases through \(m=48\). The independent short-block multiplicity in the nested family produced the log-concavity failure. No non-unimodal slice was found; the certified slice itself has its mode at \(q=75\).
