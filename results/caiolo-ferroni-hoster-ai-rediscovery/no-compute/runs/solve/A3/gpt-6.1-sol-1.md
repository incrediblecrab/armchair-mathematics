**Conjecture 7.3 is false.** Below is an explicit family of rank-five matroids \(M_q\), for every prime power \(q\ge128\), whose dual Chow polynomials have **no real zeros**. All coefficient formulas and inequalities are exact.

## 1. The matroids

Let \(K=\mathbb F_{q^4}\), let \(U=\mathbb F_q^4\), and fix bases \(e_1,\ldots,e_4\) of \(U\) and \(\alpha_1,\ldots,\alpha_4\) of \(K\) over \(\mathbb F_q\). For each linear map \(T:U\to K\), put
\[
G_T=\{(u,T(u)):u\in U\}\subseteq U\oplus K,
\qquad
\phi(T)=\sum_{j=1}^4\alpha_jT(e_j)\in K.
\]
Write \(\mathbb P(G_T)\) for the projective points of \(G_T\).

Adjoin a set \(X=\{p_z:z\in K\}\) of \(q^4\) auxiliary elements, and form
\[
Q=\mathrm{PG}(7,q)\oplus U_{q^4,q^4},
\qquad N=\operatorname{Tr}_5(Q).
\]
For every \(T\in\operatorname{Hom}_{\mathbb F_q}(U,K)\), select the block
\[
H_T=\mathbb P(G_T)\cup\{p_{\phi(T)}\}.
\]
Define \(M_q\) by simultaneously coalescing these \(q^{16}\) blocks in \(N\).

Here is verification that this coalescence exists. A nonzero rank-one map has
\(T(e_j)=c_jv\), where \(v\ne0\) and \(c_j\in\mathbb F_q\), and hence
\[
\phi(T)=v\sum_jc_j\alpha_j\ne0.
\]
Consequently, if \(T\ne S\) and \(\phi(T)=\phi(S)\), then
\(\operatorname{rank}(T-S)\ge2\), so
\[
\dim(G_T\cap G_S)\le2.
\]
Thus two distinct blocks with the same auxiliary point intersect in rank at most \(3\). Blocks with different auxiliary points also intersect in rank at most \(3\), since distinct four-dimensional graphs intersect in dimension at most \(3\).

Moreover, each \(H_T\) is a rank-five flat of \(Q\). For every independent four-element set \(I\subseteq H_T\),
\[
\operatorname{cl}_{N}(I)=\operatorname{cl}_{Q}(I)\subseteq H_T.
\]
These are precisely the hyperplane-coalescence hypotheses of Lemma 3.7 in Bérczi–Coron–Eur–Li.

In particular, this specifies a simple rank-five matroid explicitly. Equivalently, its bases are the five-element independent sets of \(Q\) not contained in any \(H_T\). Its ground-set size is
\[
|E(M_q)|=\frac{q^8-1}{q-1}+q^4.
\]

## 2. Its exact dual Chow polynomial

For a rank-five matroid, Theorem 4.9 of Caiolo–Ferroni–Hoster gives
\[
H_M^*(x)=A(1+x)^4+Bx(1+x)^2+Cx^2,
\]
where
\[
A=\beta_M(1234),\qquad
B=\beta_M(234)+\beta_M(134)+\beta_M(124),\qquad
C=\beta_M(24).
\]

We now give closed formulas for all three coefficients.

Set
\[
n=q^4,\qquad e_j=\binom nj,\qquad
g_i={8\brack i}_q
=\prod_{j=0}^{i-1}\frac{q^{8-j}-1}{q^{i-j}-1},
\]
and define
\[
\begin{aligned}
u&=q^3+q^2+q+1,\\
v&=q^2+q+1,\\
w&=q^4+q^3+2q^2+q+1,\\
t&=3q^3+4q^2+4q,\\
s&=3q^5+4q^4+3q^3+q^2,\\
\ell&=3q^6+5q^5+7q^4+5q^3+2q^2.
\end{aligned}
\]
Finally, put
\[
D=
4e_3+4g_1e_2+2(q+1)g_2n+2q(q+1)g_3
 +(q-1)g_2-2g_1-2n+3.
\]

The exact answer is
\[
\boxed{\begin{aligned}
A_q={}&
\binom{n-1}{4}
+g_1\binom{n-1}{3}
+qg_2\binom{n-1}{2}
+q^3g_3(n-1)+q^6g_4-q^{22},\\[2mm]
B_q={}&
11(e_4+g_1e_3)+(7q+4)g_2e_2
+t g_3n+s g_4-D-q^{16}\ell,\\[2mm]
C_q={}&
5(e_4+g_1e_3)+(2q+3)g_2e_2
+(2q^2+2q+1)g_3n+(w-1)g_4\\
&\hspace{12mm}-e_2-g_1n-g_2+1
-2q^{17}(q+1)u.
\end{aligned}}
\]
Thus, as an ordinary quartic,
\[
\boxed{
H_{M_q}^*(x)=
A_q+(4A_q+B_q)x+(6A_q+2B_q+C_q)x^2
 +(4A_q+B_q)x^3+A_qx^4.}
\]
These finite-product and binomial expressions specify the coefficients exactly for every \(q\); in particular, \(q=128\) gives a single explicit counterexample.

### Derivation of the formulas

Every selected block has old restriction
\[
L=\mathrm{PG}(3,q)\oplus U_{1,1}.
\]
For \(S\subseteq[3]\), coalescence changes flag numbers by
\[
\alpha_{M_q}(S4)-\alpha_N(S4)
=q^{16}\bigl(\alpha_L(S)-\alpha_L(S4)\bigr),
\]
and leaves flags avoiding rank \(4\) unchanged. Inclusion–exclusion therefore gives
\[
\beta_{M_q}(S4)-\beta_N(S4)=-q^{16}\beta_L(S4).
\]
All flag numbers occurring in the dual gamma expansion contain rank \(4\). Consequently,
\[
H_{M_q}^*(x)=H_N^*(x)-q^{16}H_L^*(x).
\]
Direct flag counting in \(L\) gives
\[
H_L^*(x)=q^6(1+x)^4+\ell x(1+x)^2+2q(q+1)u\,x^2.
\]

For completeness, the ambient counts needed for \(N\) are particularly short. Its rank-four flats have restrictions
\(\mathrm{PG}(a-1,q)\oplus U_{4-a,4-a}\). Their multiplicities and local flag data are:
\[
\begin{array}{c|c|c|c|c}
a&\text{multiplicity}&|\mu|&
\beta(12)+\beta(13)+\beta(23)&
\#\text{rank-two flats}\\ \hline
0,1&e_4+g_1e_3&1&11&6\\
2&g_2e_2&q&7q+4&2q+4\\
3&g_3n&q^3&t&2v\\
4&g_4&q^6&s&w
\end{array}
\]
For every \(S\subseteq[3]\),
\[
\beta_N(S4)=
\sum_{\substack{F\in L(N)\\r(F)=4}}\beta_{[0,F]}(S)-\beta_N(S).
\]
Here
\[
D=\beta_N(12)+\beta_N(13)+\beta_N(23),
\]
and \(N\) has \(e_2+g_1n+g_2\) rank-two flats. The table therefore yields the displayed \(B_q,C_q\).

For \(A_q\), summing the product Möbius functions through rank four gives
\[
A_N=\sum_{a=0}^4g_aq^{\binom a2}\binom{n-1}{4-a}.
\]
Subtracting the local contribution \(q^{16}q^6=q^{22}\) gives the displayed \(A_q\).

## 3. Exact certificate of non-real-rootedness

We prove, for every prime power \(q\ge128\),
\[
A_q\ge q^{22},\qquad C_q\ge q^{21},\qquad 0\le B_q<22q^{21}.
\]

First, Gaussian coefficients satisfy
\[
g_i\ge q^{i(8-i)}.
\]
Also, for \(q\ge2\),
\[
\binom{q^4-1}{2}\ge q^5.
\]
Since \(q^6g_4-q^{22}\ge0\), the formula for \(A_q\) implies
\[
A_q\ge q^{18}(q^4-1)+q^{13}q^5=q^{22}.
\]

For \(C_q\), two useful exact inequalities are
\[
g_3\ge q^{12}u,\qquad g_2\ge ng_1.
\]
The first counts graphs of maps from three-dimensional subspaces of \(U\) into \(K\). The second follows from
\[
\frac{g_2}{g_1}=\frac{q^7-1}{q^2-1}>q^5>q^4.
\]
Hence
\[
(2q^2+2q+1)ng_3-2q^{17}(q+1)u
=ng_3+2q(q+1)(ng_3-q^{16}u)\ge ng_3.
\]
Furthermore,
\[
3g_2e_2-e_2-g_1n-g_2+1\ge0.
\]
Discarding only nonnegative terms from the exact formula now gives
\[
\begin{aligned}
C_q
&\ge2qg_2e_2+ng_3\\
&\ge q^{13}n(n-1)+q^{15}n\\
&=q^{21}-q^{17}+q^{19}\ge q^{21}.
\end{aligned}
\]

For the upper bound on \(B_q\), when \(q\ge4\),
\[
g_i\le\left(1+\frac2q\right)q^{i(8-i)}.
\]
Indeed,
\[
\prod_{j=1}^i(1-q^{-j})
\ge1-\sum_{j=1}^iq^{-j}
\ge\frac{q-2}{q-1}.
\]
The following bounds therefore hold:
\[
\begin{aligned}
11(e_4+g_1e_3)&\le3q^{19},\\
(7q+4)g_2e_2&\le6q^{21},\\
tng_3-q^{16}\ell
&\le
\left(5+\frac{12}{q}+\frac8{q^2}\right)q^{21}
\le\frac{17}{2}q^{21},\\
sg_4&\le7q^{21}.
\end{aligned}
\]
Because geometric lattices have nonnegative flag \(h\)-numbers, \(D\ge0\) and \(B_q\ge0\). Thus
\[
B_q\le
\left(\frac3{16}+6+\frac{17}{2}+7\right)q^{21}
=\frac{347}{16}q^{21}<22q^{21}.
\]

It follows, entirely in exact arithmetic, that
\[
\boxed{
B_q^2-4A_qC_q
<(484-4q)q^{42}
\le-28q^{42}<0
\qquad(q\ge128).}
\]

Finally, write
\[
\Gamma_q(y)=A_q+B_qy+C_qy^2.
\]
Its discriminant is negative and \(C_q>0\), so \(\Gamma_q(y)>0\) for every real \(y\). For real \(x\ne-1\),
\[
H_{M_q}^*(x)
=(1+x)^4\Gamma_q\!\left(\frac{x}{(1+x)^2}\right)>0,
\]
while \(H_{M_q}^*(-1)=C_q>0\).

Therefore this degree-four polynomial has **four non-real zeros**, disproving Conjecture 7.3 already in rank five.
