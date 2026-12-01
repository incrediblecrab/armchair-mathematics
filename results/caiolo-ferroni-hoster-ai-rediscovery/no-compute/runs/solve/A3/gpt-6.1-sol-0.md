**Conjecture 7.3 is false, already in rank five.** The explicit family below has dual Chow polynomials with **no real zeros**. All coefficient formulas and inequalities are exact.

## 1. The matroids

Let \(q\ge 2048\) be any prime power, and put
\[
K=\mathbb F_{q^4},\qquad N=q^4.
\]
Regard \(V=K\oplus K\) as an eight-dimensional \(\mathbb F_q\)-vector space. Start with
\[
T_q=\operatorname{Tr}_5\!\left(\operatorname{PG}(7,q)\oplus U_{N,N}\right),
\]
where the auxiliary elements of the free summand are indexed as
\[
X=\{p_t:t\in K\}.
\]

For each \(\mathbf a=(a_0,a_1,a_2,a_3)\in K^4\), define
\[
f_{\mathbf a}(z)=a_0z+a_1z^q+a_2z^{q^2}+a_3z^{q^3},
\qquad
\Gamma_{\mathbf a}=\{(z,f_{\mathbf a}(z)):z\in K\}.
\]
Each \(\Gamma_{\mathbf a}\) has \(\mathbb F_q\)-dimension four. Select the \(q^{16}\) blocks
\[
H_{\mathbf a}=\mathbb P(\Gamma_{\mathbf a})\cup\{p_{a_3}\}.
\]
Define \(M_q\) by simultaneously coalescing these blocks in \(T_q\).

Here is the verification that coalescence is valid. Distinct tuples define distinct maps, since a nonzero polynomial of degree at most \(q^3\) cannot vanish on all \(q^4\) elements of \(K\). Moreover,
\[
\dim(\Gamma_{\mathbf a}\cap\Gamma_{\mathbf b})
=\dim\ker(f_{\mathbf a}-f_{\mathbf b})
\le
\begin{cases}
2,&a_3=b_3,\\
3,&a_3\ne b_3.
\end{cases}
\]
In the first case the blocks share their auxiliary point; in the second they do not. Consequently, distinct blocks intersect in rank at most three.

Each block is a proper rank-five flat of the untruncated direct sum. Thus, for every independent four-element subset \(I\subseteq H_{\mathbf a}\),
\[
\operatorname{cl}_{T_q}(I)
=\operatorname{cl}_{\operatorname{PG}(7,q)\oplus U_{N,N}}(I)
\subseteq H_{\mathbf a}.
\]
These are precisely the hypotheses of the hyperplane-coalescence criterion. Hence \(M_q\) is a well-defined simple rank-five matroid, on
\[
\frac{q^8-1}{q-1}+q^4
\]
elements.

## 2. Effect of coalescence on the dual Chow polynomial

For any rank-five bounded graded poset, Theorem 4.9 of Caiolo–Ferroni–Hoster gives
\[
H^*(x)=a(1+x)^4+b\,x(1+x)^2+c\,x^2,
\]
where
\[
a=\beta(1234),\qquad
b=\beta(234)+\beta(134)+\beta(124),\qquad
c=\beta(24).
\tag{1}
\]

Every block above has old restriction
\[
Q_q=\operatorname{PG}(3,q)\oplus U_{1,1}.
\]
For \(S\subseteq\{1,2,3\}\), coalescing one block changes the flag count at \(S\cup\{4\}\) by
\[
\alpha_{Q_q}(S)-\alpha_{Q_q}(S\cup\{4\}),
\]
and leaves flag counts avoiding rank four unchanged. This is the flag-vector difference between
\(\operatorname{aug}^*(\operatorname{trunc}(Q_q))\) and \(Q_q\).

The former poset has \(\beta(S)=0\) whenever \(4\in S\), so its dual Chow polynomial vanishes by (1). Different blocks contain no common old hyperplane, making the corrections additive. Therefore
\[
H^*_{M_q}(x)=H^*_{T_q}(x)-q^{16}H^*_{Q_q}(x).
\tag{2}
\]

Writing
\[
\begin{aligned}
u(q)&=3q^6+5q^5+7q^4+5q^3+2q^2,\\
v(q)&=2q(q+1)^2(q^2+1),
\end{aligned}
\]
the block polynomial is
\[
H^*_{Q_q}(x)=q^6(1+x)^4+u(q)x(1+x)^2+v(q)x^2.
\tag{3}
\]
For example, with
\[
h=q^3+q^2+q+1,\qquad
j=q^4+q^3+2q^2+q+1,
\]
its three gamma coefficients are
\[
q^6,\qquad 3q^3h+2q^2j-2q^6=u(q),\qquad
2h(q^2+q)=v(q).
\]

## 3. Exact dual Chow polynomial

Define the following explicit integers:
\[
G_i=\genfrac{[}{]}{0pt}{}{8}{i}_q
=\prod_{r=0}^{i-1}\frac{q^{8-r}-1}{q^{i-r}-1},
\qquad
D_i=\binom{N}{i},\qquad N=q^4,
\]
and put
\[
d(q)=3q^5+4q^4+3q^3+q^2.
\]

Then the exact answer is
\[
\boxed{
H^*_{M_q}(x)=a_q(1+x)^4+b_qx(1+x)^2+c_qx^2
}
\tag{4}
\]
with
\[
\boxed{
\begin{aligned}
a_q={}&q^6G_4+q^3(N-1)G_3
 +q\binom{N-1}{2}G_2
 +\binom{N-1}{3}G_1+\binom{N-1}{4}-q^{22},
\\[2mm]
b_q={}&11(D_4+G_1D_3)+(7q+4)G_2D_2\\
&+(3q^3+4q^2+4q)NG_3+d(q)G_4\\
&-4(D_3+G_1D_2)-2(q+1)NG_2-2q(q+1)G_3\\
&+(1-q)G_2+2(G_1+N)-3-q^{16}u(q),
\\[2mm]
c_q={}&5(D_4+G_1D_3)+(2q+3)G_2D_2\\
&+(2q^2+2q+1)NG_3+(q^4+q^3+2q^2+q)G_4\\
&-G_2-NG_1-D_2+1-q^{16}v(q).
\end{aligned}}
\tag{5}
\]
Thus, in ordinary monomial form, the polynomial is exactly
\[
a_q+(4a_q+b_q)x+(6a_q+2b_q+c_q)x^2
 +(4a_q+b_q)x^3+a_qx^4.
\]

For completeness, here is the flag calculation underlying (5). A proper flat of \(T_q\) has type \((i,j)\), with \(i+j\le4\), and occurs \(G_iD_j\) times. Its lower interval is
\[
L(\operatorname{PG}(i-1,q))\times B_j,
\]
with Möbius number \((-1)^{i+j}q^{\binom i2}\). Consequently,
\[
a_{T_q}
=\sum_{i=0}^4q^{\binom i2}G_i\binom{N-1}{4-i},
\]
giving the first formula after (2).

Expanding the three flag \(h\)-numbers defining \(b\) gives
\[
\begin{aligned}
b={}&-3+2W_1+2W_2+2W_3+3W_4\\
&-\alpha(12)-\alpha(13)-\alpha(23)
 -2\alpha(14)-2\alpha(24)-2\alpha(34)\\
&+\alpha(124)+\alpha(134)+\alpha(234),
\end{aligned}
\]
while \(c=\alpha(24)-W_2-W_4+1\).

Grouping these expressions by their largest flat, the rank-four contributions are:

| Lower interval | Number of flats | Contribution to \(b\), per flat | Contribution to \(c\), per flat |
|---|---:|---:|---:|
| \(B_4\) | \(D_4+G_1D_3\) | \(11\) | \(5\) |
| \(L(\operatorname{PG}(1,q))\times B_2\) | \(G_2D_2\) | \(7q+4\) | \(2q+3\) |
| \(L(\operatorname{PG}(2,q))\times B_1\) | \(NG_3\) | \(3q^3+4q^2+4q\) | \(2q^2+2q+1\) |
| \(L(\operatorname{PG}(3,q))\) | \(G_4\) | \(d(q)\) | \(q^4+q^3+2q^2+q\) |

The lower-rank contribution to \(b\) is
\[
-3+2(G_1+N)+(1-q)G_2
-4(D_3+G_1D_2)-2(q+1)NG_2-2q(q+1)G_3,
\]
and that to \(c\) is \(1-G_2-NG_1-D_2\). Subtracting (3) \(q^{16}\) times proves all of (5).

## 4. Exact certificate that the zeros are non-real

We prove
\[
b_q^2-4a_qc_q<0
\tag{6}
\]
using only rational inequalities.

For \(q\ge4\), the Gaussian coefficients satisfy
\[
q^{i(8-i)}\le G_i
\le \left(1+\frac2q\right)q^{i(8-i)}
\le2q^{i(8-i)}.
\tag{7}
\]
Indeed, their normalized product is bounded above by
\[
\prod_{r=1}^i(1-q^{-r})^{-1}
\le\frac{q-1}{q-2}\le1+\frac2q.
\]
In particular,
\[
0\le G_3-q^{15}\le2q^{14}.
\]

The formula for \(a_q\), together with \(q^6G_4\ge q^{22}\), immediately gives
\[
a_q\ge q^3(N-1)G_3
\ge q^{22}-q^{18}\ge\frac12q^{22}.
\tag{8}
\]

For \(b_q\), cancel its \(3q^{22}\) terms and discard the remaining negative terms:
\[
\begin{aligned}
b_q\le{}&
3q^7(G_3-q^{15})+(4q^2+4q)NG_3+d(q)G_4\\
&+(7q+4)G_2D_2+11(D_4+G_1D_3)+2(G_1+N).
\end{aligned}
\]
Using (7) and \(D_i\le q^{4i}/i!\), the six displayed terms are bounded respectively by
\[
6q^{21},\quad10q^{21},\quad9q^{21},\quad
8q^{21},\quad q^{21},\quad q^{21}.
\]
Since geometric lattices have nonnegative flag \(h\)-vectors, \(b_q\ge0\). Hence
\[
0\le b_q\le35q^{21}.
\tag{9}
\]

Finally, \(G_2+NG_1+D_2\le4q^{12}\), and retaining only two positive terms in the formula for \(c_q\) yields
\[
\begin{aligned}
c_q
&\ge 2qG_2D_2+2q^2NG_3-q^{16}v(q)-4q^{12}\\
&\ge q^{21}-4q^{20}-4q^{19}-4q^{18}-3q^{17}-4q^{12}\\
&\ge q^{21}-19q^{20}
\ge\frac12q^{21}
\qquad(q\ge2048).
\end{aligned}
\tag{10}
\]

Combining (8)–(10),
\[
\boxed{
b_q^2-4a_qc_q
\le1225q^{42}-q^{43}
=q^{42}(1225-q)
\le-823q^{42}<0.
}
\]

Therefore the quadratic \(a_q+b_qz+c_qz^2\) is strictly positive for every real \(z\). For real \(x\ne-1\), equation (4) becomes
\[
H^*_{M_q}(x)
=(1+x)^4
\left(
a_q+b_q\frac{x}{(1+x)^2}
+c_q\frac{x^2}{(1+x)^4}
\right)>0,
\]
and \(H^*_{M_q}(-1)=c_q>0\).

Thus **all four zeros of \(H^*_{M_q}\) are non-real**. Taking \(q=2048=2^{11}\) gives one concrete counterexample; every prime power \(q\ge2048\) gives another.
