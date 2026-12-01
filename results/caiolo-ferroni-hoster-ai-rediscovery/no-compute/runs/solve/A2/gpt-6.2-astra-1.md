**Conjecture 7.3 is false already in rank \(5\).** For every prime power \(q\ge 32768\), the matroid \(M_q\) constructed below has a dual Chow polynomial with **no real zeros**. The mechanism is visible in its three \(\gamma\)-coefficients: \(\gamma_0\gamma_2\) grows one power of \(q\) faster than \(\gamma_1^2\).

### The matroid

Let \(U=\mathbb F_q^4\), let \(K=\mathbb F_{q^4}\), and regard \(U\oplus K\) as an eight-dimensional \(\mathbb F_q\)-space. Write \(P_d=\mathrm{PG}(d-1,q)\), with \(P_0\) empty. Take the projective geometry \(P_8\) on \(U\oplus K\), adjoin a set of \(m=q^4\) coloops \(\{p_z:z\in K\}\), and truncate the direct sum to rank \(5\). Call this matroid \(T\).

Fix bases \(e_1,\ldots,e_4\) of \(U\) and \(\alpha_1,\ldots,\alpha_4\) of \(K\) over \(\mathbb F_q\). For every \(\mathbb F_q\)-linear map \(A:U\to K\), put
\[
G_A=\{(u,A(u)):u\in U\},\qquad
\phi(A)=\sum_{i=1}^4\alpha_i A(e_i),\qquad
H_A=P(G_A)\cup\{p_{\phi(A)}\}.
\]
Define \(M_q\) by making each of the \(q^{16}\) sets \(H_A\) a hyperplane of \(T\) via hyperplane coalescence. Explicitly, its rank function is that of \(T\), except that a spanning set of \(T\) contained in any \(H_A\) has rank \(4\) in \(M_q\).

To verify this construction, notice that \(\ker\phi\) has no rank-one map: if \(A(e_i)=c_i v\) with \(v\ne0\) and \(c_i\in\mathbb F_q\), then \(\phi(A)=0\) forces \(\sum_i c_i\alpha_i=0\), hence every \(c_i=0\). Thus distinct blocks with the same auxiliary point have graph intersection of dimension at most \(2\); blocks with different auxiliary points have intersection of rank at most \(3\) as well. Each block is a rank-\(5\) flat before truncation, so it contains the closure in \(T\) of each of its independent four-element subsets. These are precisely the two hypotheses of the coalescence criterion, Lemma 3.7 of Bérczi–Coron–Eur–Li.

### Exact dual Chow polynomial

Use the Gaussian binomial convention
\[
{d\brack i}_q=\prod_{j=0}^{i-1}\frac{q^{d-j}-1}{q^{i-j}-1},
\qquad A_i={8\brack i}_q,\quad L={4\brack1}_q,\quad B={4\brack2}_q.
\]
Set
\[
D=mA_3-q^{16}L,\qquad
X=A_2\binom m2,\qquad
Y=A_1\binom m3+\binom m4.
\]
Then the answer for the entire family is the quartic
\[
\boxed{\displaystyle
H^*_{M_q}(x)=\gamma_0(1+x)^4+\gamma_1x(1+x)^2+\gamma_2x^2,}
\]
where \((\gamma_0,\gamma_1,\gamma_2)\) is the sum of the following rows, each multiplied by its weight:
    
| Weight | First entry | Second entry | Third entry |
|---:|---:|---:|---:|
| \(A_4\) | \(q^6\) | \(3q^5+4q^4+3q^3+q^2\) | \(B-1\) |
| \(q^{16}\) | \(1-L+qB\) | \(2(q+1)B-2\) | \(L\) |
| \(D\) | \(q^3\) | \(3q^3+4q^2+4q\) | \(2q^2+2q+1\) |
| \(X\) | \(q\) | \(7q+4\) | \(2q+3\) |
| \(Y\) | \(1\) | \(11\) | \(5\) |
| \(-1\) | \(V_0\) | \(V_1\) | \(V_2\) |

Here the last row is given explicitly by
\[
\begin{aligned}
V_0={}&-1+A_1+m-qA_2-mA_1-\binom m2
       +q^3 A_3+qmA_2+\binom m2 A_1+\binom m3,\\
V_1={}&3-2(A_1+m)+(q-1)A_2+2(q^2+q)A_3
       +2(q+1)mA_2+4\binom m2 A_1+4\binom m3,\\
V_2={}&A_2+mA_1+\binom m2-1 .
\end{aligned}
\]

To derive the table, write \(\beta\) for the flag \(h\)-vector. Theorem 4.9 of Caiolo–Ferroni–Hoster gives the rank-\(5\) coefficient \(\gamma_j\) as the sum of \(\beta([4]\setminus S)\) over stable \(j\)-subsets \(S\subseteq[3]\). **Every one of these flag entries includes rank \(4\).** For \(J\subseteq[3]\), separating flags according to their hyperplane and applying flag inclusion–exclusion gives
\[
\beta_{M_q}(J\cup\{4\})
=\sum_{H\text{ hyperplane}}\beta_{M_q|H}(J)
 -\beta_{\operatorname{Tr}_4 M_q}(J).
\]
Consequently each rank-\(4\) restriction contributes the vector
\[
\bigl(\beta(123),\ \beta(12)+\beta(13)+\beta(23),\ \beta(2)\bigr),
\]
and the rank-\(4\) truncation contributes the negative of that vector.

For clarity, the formulas for \(V\) above also compute this vector for any \(\operatorname{Tr}_4(P_d\oplus U_{b,b})\): replace \(A_i\) by \({d\brack i}_q\) and \(m\) by \(b\). Indeed, a lower flat of type \((i,j)\) has multiplicity \({d\brack i}_q\binom bj\) and Möbius number \((-1)^{i+j}q^{\binom i2}\). Summing those Möbius numbers in ranks \(0\) through \(3\) and negating gives the first entry. The third is the number of rank-\(2\) flats minus one. For the middle entry, sum the three two-rank flag counts, subtract twice the total number of proper nonempty flats, and add three. A rank-\(2\) flat of type \((i,j)\) contains \({i\brack1}_q+j\) points; a rank-\(3\) flat of that type contains this many points and equally many lines. This gives exactly the displayed middle-entry formula.

It remains to identify the weights. Before coalescence the hyperplanes have types \((a,b)\) with \(a+b=4\), where \(a\) is the projective rank and \(b\) the number of auxiliary points. The first row counts all type-\((4,0)\) hyperplanes. Each coalesced block replaces one such hyperplane by a restriction \(\operatorname{Tr}_4(P_4\oplus U_{1,1})\); the **difference** is the second row. Each block also absorbs \(L\) old type-\((3,1)\) hyperplanes, leaving \(D\) of that type. Types \((2,2)\), \((1,3)\), and \((0,4)\) are unchanged; the last two are both Boolean. Finally, coalescence preserves all flats through rank \(3\), so the truncation correction is exactly \(V\).

### Exact certificate of non-real-rootedness

For \(q\ge4\),
\[
q^{i(d-i)}\le {d\brack i}_q\le 2q^{i(d-i)}.
\]
The upper bound follows from \(\prod_{j=1}^i(1-q^{-j})\ge 1-\sum_{j\ge1}q^{-j}\ge 2/3\). We also need the cancellation in \(D\): a three-space disjoint from the vertical space \(K\) is the graph of a map on a three-dimensional subspace of \(U\), so there are exactly \(Lq^{12}\) such spaces. Hence \(D/m=A_3-Lq^{12}\) counts three-spaces meeting \(K\) nontrivially. Counting a line in that intersection gives
\[
0\le D\le mL{7\brack2}_q\le4q^{17}.
\]
The other weights satisfy
\[
q^{20}/4\le X\le q^{20},\qquad Y\le3q^{19}.
\]

The explicit correction terms give \(V_0\le10q^{18}\) and \(V_2\le5q^{12}\). Thus the first row alone in the first column, and the \(X\)-row alone in the third column, give
\[
\gamma_0\ge q^{22}-10q^{18}\ge \tfrac12 q^{22},\qquad
\gamma_2\ge 2qX-5q^{12}\ge \tfrac14 q^{21}.
\]
All discarded positive-weight contributions in these columns are nonnegative. Likewise \(V_1\ge0\) and \(\gamma_1\ge0\) by flag \(h\)-nonnegativity for geometric lattices. Bounding the five positive-weight rows of the middle column gives
\[
\gamma_1\le
22q^{21}+8q^{21}+44q^{20}+11q^{21}+33q^{19}
\le118q^{21}.
\]
In particular, for \(q\ge32768\),
\[
\gamma_1^2\le 13924q^{42}
<\tfrac12q^{43}\le4\gamma_0\gamma_2.
\]

Therefore \(\gamma_0+\gamma_1t+\gamma_2t^2\) is strictly positive on the real line. For real \(x\ne-1\), substituting \(t=x/(1+x)^2\) and multiplying by \((1+x)^4\) shows that \(H^*_{M_q}(x)>0\); at \(x=-1\) its value is \(\gamma_2>0\). Since \(\gamma_0>0\), this is a genuine quartic, and **all four of its zeros are non-real**.
