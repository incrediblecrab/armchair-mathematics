**Conjecture 7.3 is false.** For every prime power \(q\ge 1024\), the rank-five matroid \(M_q\) constructed below has a dual Chow polynomial with **no real zeros**. The mechanism is that hyperplane coalescence removes almost all hyperplanes of one type while preserving those of another. In the rank-five \(\gamma\)-expansion, this makes \(4\gamma_0\gamma_2>\gamma_1^2\).

### The matroid

Let \(U=\mathbb F_q^4\), \(K=\mathbb F_{q^4}\), and \(V=U\oplus K\), viewed as an eight-dimensional \(\mathbb F_q\)-space. Start with the rank-five truncation of
\[
\operatorname{PG}(7,q)\ \oplus\ U_{m,m},\qquad m=q^4,
\]
where the free summand has points \(p_c\) indexed by \(c\in K\). Write \(P(W)\) for the projective points of a subspace \(W\subseteq V\).

Fix bases \(e_1,\ldots,e_4\) of \(U\) and \(\alpha_1,\ldots,\alpha_4\) of \(K\) over \(\mathbb F_q\). For each linear map \(A:U\to K\), set
\[
\phi(A)=\sum_{i=1}^4\alpha_i A(e_i),\qquad
\Gamma_A=\{(u,A(u)):u\in U\},\qquad
H_A=P(\Gamma_A)\cup\{p_{\phi(A)}\}.
\]
**Coalesce all \(D=q^{16}\) blocks \(H_A\)** to obtain \(M_q\). Equivalently, its bases are the independent five-element sets of the original direct sum that are not contained in any \(H_A\).

To verify coalescence, each block is a rank-five flat before truncation, so it contains the closure of each of its independent four-element subsets after truncation. Distinct blocks intersect in rank at most three: if their auxiliary points differ, their graphs meet in dimension at most three; if their auxiliary points agree, their graphs meet in dimension at most two. Indeed, \(\ker\phi\) contains no rank-one map: such a map would have \(A(e_i)=d_i z\) for \(z\ne0\) and \(d_i\in\mathbb F_q\) not all zero, giving \(\phi(A)=z\sum_i d_i\alpha_i\ne0\). These are precisely the hypotheses of the Bérczi–Coron–Eur–Li coalescence criterion.

### Exact dual Chow polynomial

Write \(G_i={8\brack i}_q\) for the Gaussian binomial coefficient, and put
\[
p=q^3+q^2+q+1,\qquad w=q^4+q^3+2q^2+q+1.
\]
The following table gives the hyperplane multiplicities \(n\) and their contributions \((a,b,c)\). A type \((d,e)\) has \(d\) projective dimensions **in vector-space rank** and \(e\) auxiliary points; in particular, type \((4,1)\) is a coalesced hyperplane.
\[
\begin{array}{c|r|c|c|c}
\text{type}&n&a&b&c\\ \hline
(4,0)&G_4-D&q^6&b_0&w-1\\
(4,1)&D&q^6+q^5+q^4+q^3&b_+&w+p-1\\
(3,1)&mG_3-pD&q^3&3q^3+4q^2+4q&2q^2+2q+1\\
(2,2)&G_2\binom m2&q&7q+4&2q+3\\
\text{Boolean rank four}&G_1\binom m3+\binom m4&1&11&5
\end{array}
\]
Here
\[
b_0=3q^5+4q^4+3q^3+q^2,\qquad
b_+=5q^5+8q^4+9q^3+7q^2+4q.
\]
For the correction term put \(J=G_1\binom m2+\binom m3\) and
\[
\begin{aligned}
A_0&=-1+G_1+m-qG_2-mG_1-\binom m2+q^3G_3+qmG_2+J,\\
B_0&=3-2(G_1+m)+(q-1)G_2+2(q^2+q)G_3+2(q+1)mG_2+4J,\\
C_0&=G_2+mG_1+\binom m2-1.
\end{aligned}
\]
Then the exact polynomial for the family is
\[
\boxed{\displaystyle
H^*_{M_q}(x)=g_0(1+x)^4+g_1x(1+x)^2+g_2x^2,\qquad
(g_0,g_1,g_2)=\sum_{\text{five rows}}n(a,b,c)-(A_0,B_0,C_0).
}
\]
In particular, \(q=1024\) in this closed formula gives a single explicit counterexample.

Here is the derivation. For a rank-four matroid \(N\), abbreviating rank sets by their digits, put
\[
v(N)=\bigl(\beta_N(123),\
\beta_N(12)+\beta_N(13)+\beta_N(23),\
\beta_N(2)\bigr).
\]
Every complement appearing in the rank-five dual \(\gamma\)-expansion of Caiolo–Ferroni–Hoster contains rank \(4\): the stable subsets of \(\{1,2,3\}\) are the empty set, the three singletons, and \(\{1,3\}\). For \(S\subseteq\{1,2,3\}\), flag inclusion–exclusion gives
\[
\beta_{M_q}(S\cup\{4\})
=\sum_{H\text{ hyperplane}}\beta_{M_q|H}(S)
-\beta_{\operatorname{Tr}_4 M_q}(S).
\]
Thus the required vector is exactly \(\sum_H v(M_q|H)-v(\operatorname{Tr}_4 M_q)\).

For the multiplicities, each block replaces one old \((4,0)\) hyperplane and \(p={4\brack3}_q\) old \((3,1)\) hyperplanes. No old hyperplane is removed twice. The other types are unchanged. For the entries of \(v\), all flats of ranks at most three in a restriction of type \((d,e)\) are unchanged by coalescence. Those with projective rank \(i\) and \(j\) auxiliary points have multiplicity \({d\brack i}_q\binom ej\) and Möbius value \((-1)^{i+j}q^{\binom i2}\). The first entry of \(v\) is minus the sum of these Möbius values over ranks zero through three. The second is
\[
3-2(W_1+W_2+W_3)+\alpha(12)+\alpha(13)+\alpha(23),
\]
and the third is \(W_2-1\). Counting gives exactly the expressions \(A_0,B_0,C_0\) above with \(G_i,m\) replaced by \({d\brack i}_q,e\), respectively. This yields the five rows; taking \(d=8,e=m\) gives the truncation correction.

### Exact certificate for non-real zeros

For \(q\ge1024\), the Gaussian product formula gives
\[
q^{i(8-i)}\le G_i\le
\left(1+\frac1{q-2}\right)q^{i(8-i)}
\le 2q^{i(8-i)}.
\]
Indeed, the normalized denominator product is at least \(1-\sum_{j\ge1}q^{-j}=1-1/(q-1)\). Crucially, since \(p\ge q^3+q^2\), the number of surviving \((3,1)\) hyperplanes satisfies
\[
mG_3-pD
\le q^{19}\left(\frac1{q-2}-\frac1q\right)
\le 4q^{17}.
\]

The exact correction formulas give \(A_0\le10q^{18}\) and \(C_0\le5q^{12}\). Keeping just the coalesced row for \(g_0\) and the \((2,2)\) row for \(g_2\), and using \(\binom m2\ge m^2/4\), yields
\[
g_0\ge q^{22}-10q^{18}\ge \tfrac12q^{22},\qquad
g_2\ge \tfrac12q^{21}-5q^{12}\ge \tfrac14q^{21}.
\]
For \(g_1\), both \(g_1\) and the subtracted \(B_0\) are nonnegative by flag \(h\)-nonnegativity for geometric lattices. The two projective-rank-four rows together contribute at most \(G_4(6q^5)\); the remaining three rows give the next three terms below:
\[
0\le g_1\le
12q^{21}+16q^{20}+8q^{21}+33q^{19}<21q^{21}.
\]
Consequently the \(\gamma\)-quadratic has strictly negative discriminant:
\[
g_1^2-4g_0g_2
<q^{42}\left(441-\frac q2\right)<0.
\]

Since \(g_2>0\), the quadratic \(g_0+g_1y+g_2y^2\) is positive for every real \(y\). For real \(x\ne-1\), substitute \(y=x/(1+x)^2\) and multiply by \((1+x)^4\); at \(x=-1\), the dual Chow polynomial equals \(g_2>0\). Thus \(H^*_{M_q}\) is a quartic positive on the entire real line: **all four of its zeros are non-real**.
