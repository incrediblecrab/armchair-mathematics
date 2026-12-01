**Conjecture 7.3 is false.** The following explicit rank-5 matroid has a dual Chow polynomial with **no real zeros**. The construction also gives an infinite family of counterexamples.

## 1. The matroid

Take
\[
q=2048=2^{11},\qquad K=\mathbb F_{q^4},\qquad N=q^4.
\]
Fix an \(\mathbb F_q\)-basis \(\alpha_1,\ldots,\alpha_4\) of \(K\). Set
\[
V=\mathbb F_q^4\oplus K,
\]
an eight-dimensional \(\mathbb F_q\)-space. Introduce auxiliary elements \(p_s\), one for each \(s\in K\), and let
\[
Q=\operatorname{PG}(7,q)\oplus U_{N,N},\qquad M_0=\operatorname{Tr}_5(Q).
\]
Thus the ground set is
\[
E=\mathbb P(V)\sqcup\{p_s:s\in K\}.
\]

For every \(\mathbb F_q\)-linear map \(T:\mathbb F_q^4\to K\), define
\[
G_T=\{(u,T(u)):u\in\mathbb F_q^4\},\qquad
\phi(T)=\sum_{i=1}^4\alpha_iT(e_i),
\]
and the block
\[
H_T=\mathbb P(G_T)\cup\{p_{\phi(T)}\}.
\]
There are exactly \(q^{16}\) blocks. Obtain \(M\) from \(M_0\) by hyperplane coalescence along all these blocks.

Here is verification that this defines a matroid. Each \(H_T\) is a rank-5 flat of \(Q\). For distinct maps \(T,T'\):

* If \(\phi(T)\ne\phi(T')\), their blocks intersect in \(Q\)-rank at most \(3\).
* If \(\phi(T)=\phi(T')\), then \(T-T'\) cannot have rank one. Indeed, writing a rank-one map as \(T(e_i)-T'(e_i)=c_iv\) would give
  \[
  0=\phi(T-T')=v\sum_i c_i\alpha_i,
  \]
  forcing every \(c_i=0\). Consequently, their graph intersection has dimension at most \(2\), and their block intersection again has rank at most \(3\).

Moreover, the closure of every independent four-element subset of a block stays in that block. These are precisely the coalescence conditions in Lemma 3.7 of the second supplied paper.

For complete explicitness, its rank function is
\[
r_M(S)=
\begin{cases}
4,&r_Q(S)=5\text{ and }S\subseteq H_T\text{ for some }T,\\
\min\{r_Q(S),5\},&\text{otherwise}.
\end{cases}
\]
The matroid is simple, has rank \(5\), and has
\[
\frac{q^8-1}{q-1}+q^4
\]
elements.

## 2. Its exact dual Chow polynomial

The formulas below are integer expressions specifying the polynomial exactly; no numerical approximations are used.

Put
\[
G_j={8\brack j}_q
=\prod_{i=0}^{j-1}\frac{q^{8-i}-1}{q^{j-i}-1}
\quad(1\le j\le4),\qquad n_j=\binom Nj,
\]
and define
\[
\begin{aligned}
D&=q^4+q^3+2q^2+q+1,\\
u&=3q^5+4q^4+3q^3+q^2,\\
v&=3q^6+5q^5+7q^4+5q^3+2q^2,\\
w&=2q^5+4q^4+4q^3+4q^2+2q.
\end{aligned}
\]

Define the following three explicit integers, with \(q=2048\) and \(N=q^4\):
\[
\boxed{\begin{aligned}
A={}&q^6G_4+q^3(N-1)G_3
 +q\binom{N-1}{2}G_2
 +\binom{N-1}{3}G_1+\binom{N-1}{4}-q^{22},\\[2mm]
B={}&uG_4+
 \bigl[N(3q^3+4q^2+4q)-2q^2-2q\bigr]G_3\\
&+\bigl[n_2(7q+4)-N(2q+2)+1-q\bigr]G_2\\
&+\bigl[11n_3-4n_2+2\bigr]G_1
 +11n_4-4n_3+2N-3-q^{16}v,\\[2mm]
C={}&(D-1)G_4+N(2q^2+2q+1)G_3
 +n_2(2q+3)G_2\\
&+5n_3G_1+5n_4-G_2-NG_1-n_2+1-q^{16}w.
\end{aligned}}
\]

Then the requested polynomial is exactly
\[
\boxed{
H_M^*(x)
=A(1+x)^4+B\,x(1+x)^2+C\,x^2
}
\]
or, in the ordinary monomial basis,
\[
\boxed{
H_M^*(x)
=A+(4A+B)x+(6A+2B+C)x^2+(4A+B)x^3+Ax^4.
}
\]

### Derivation of the calculation

For a rank-5 matroid, Theorem 4.9 of Caiolo–Ferroni–Hoster gives
\[
\gamma_0=\beta(1234),\qquad
\gamma_1=\beta(234)+\beta(134)+\beta(124),\qquad
\gamma_2=\beta(24).
\]

First observe a useful consequence of coalescence. If \(L\) is the old restriction to one block, then the flag-count correction is
\[
\Delta\alpha(S\cup\{4\})=\alpha_L(S)-\alpha_L(S\cup\{4\}),
\qquad S\subseteq[3].
\]
Taking flag inclusion–exclusion gives
\[
\Delta\beta(T)=-\beta_L(T)\quad(4\in T).
\]
Every flag \(h\)-number in the dual Chow expansion above contains rank \(4\). Therefore
\[
H_M^*=H_{M_0}^*-q^{16}H_L^*,
\qquad
L=\operatorname{PG}(3,q)\oplus U_{1,1}.
\]
The block polynomial is
\[
H_L^*(x)=q^6(1+x)^4+v\,x(1+x)^2+w\,x^2.
\]

We now calculate the three coefficients for \(M_0\). A proper flat of type \((j,b)\) consists of a \(j\)-dimensional geometric subspace and \(b\) auxiliary elements. It has rank \(j+b\), multiplicity
\[
G_j\binom Nb,
\]
and absolute lower Möbius number \(q^{\binom j2}\).

Consequently,
\[
\begin{aligned}
\gamma_0(M_0)
&=\sum_{j+b\le4}(-1)^{j+b}G_jq^{\binom j2}\binom Nb\\
&=\sum_{j=0}^4G_jq^{\binom j2}\binom{N-1}{4-j}.
\end{aligned}
\]
Subtracting \(q^{16}q^6=q^{22}\) gives \(A\).

For \(\gamma_2=\beta(24)\), the numbers of rank-2 flats inside a rank-4 flat of each type are
\[
\begin{array}{c|ccccc}
(j,b)&(4,0)&(3,1)&(2,2)&(1,3)&(0,4)\\ \hline
\#\text{ rank-2 flats}&D&2(q^2+q+1)&2q+4&6&6.
\end{array}
\]
Using
\[
\beta(24)=\alpha(24)-\alpha(2)-\alpha(4)+1,
\qquad
\alpha(2)=G_2+NG_1+n_2,
\]
and subtracting \(q^{16}w\) gives the displayed expression for \(C\).

For completeness, the middle gamma coefficient can be computed entirely through Möbius convolution. Write \(a(F,G)=|\mu_Q(F,G)|\). Removing rank \(i\) gives
\[
\beta_{M_0}([4]\setminus\{i\})
=\sum_{\operatorname{rk}F=i}a(0,F)|\mu_{M_0}(F,1)|
-\gamma_0(M_0).
\]
The required geometric convolution sums are
\[
U_j=\sum_{\ell=0}^j{j\brack\ell}_q
q^{\binom\ell2+\binom{j-\ell}2},
\]
with exact values
\[
\begin{array}{c|l}
j&U_j\\ \hline
0&1\\
1&2\\
2&3q+1\\
3&4q^3+2q^2+2q\\
4&5q^6+3q^5+4q^4+3q^3+q^2.
\end{array}
\]
For a flat of type \((j,b)\), the sum over all its lower flats is \(2^bU_j\). Thus
\[
\gamma_1(M_0)=
\sum_{j+b\le4}(-1)^{4-j-b}G_j\binom Nb
\left[
2^bU_j-
\left(4+\mathbf1_{j+b=4}\right)q^{\binom j2}
\right].
\]
Expanding this finite sum and subtracting \(q^{16}v\) gives exactly \(B\) above.

## 3. Exact certificate of non-real zeros

We establish bounds valid for every prime power \(q\ge8\), then specialize to \(2048\).

For \(1\le j\le4\) and \(q\ge4\),
\[
q^{j(8-j)}\le G_j
\le\left(1+\frac2q\right)q^{j(8-j)}.
\]
Indeed, the normalized Gaussian product has numerator at most \(1\), while its denominator is at least
\[
1-\sum_{i=1}^j q^{-i}
\ge1-\frac1{q-1}.
\]

### Lower bound for \(A\)

All terms in its formula except \(-q^{22}\) are nonnegative. Since
\[
q^6G_4\ge q^{22},
\]
we obtain
\[
A\ge q^3(N-1)G_3
\ge q^{22}-q^{18}
\ge\frac12q^{22}.
\]

### Lower bound for \(C\)

Using its first three positive terms and bounding the subtracted rank-2 count gives
\[
C\ge
q^{21}-q^{20}-3q^{19}-4q^{18}-3q^{17}-q^{16}
-2q^{12}-2q^{11}-q^8.
\]
Here, in particular,
\[
\begin{aligned}
(D-1)G_4&\ge q^{20}-q^{16},\\
N(2q^2+2q+1)G_3-q^{16}w
&\ge-2q^{20}-3q^{19}-4q^{18}-2q^{17},\\
n_2(2q+3)G_2&\ge q^{21}-q^{17}.
\end{aligned}
\]
For \(q\ge8\), the total normalized error is at most
\[
\frac{5913}{32768}+\frac5{8^9}<\frac12.
\]
Hence
\[
C\ge\frac12q^{21}.
\]

### Upper bound for \(B\)

Gamma positivity supplies \(B\ge0\). Dropping negative terms from its exact formula gives
\[
\begin{aligned}
B\le{}&
uG_4+\bigl[NG_3(3q^3+4q^2+4q)-q^{16}v\bigr]\\
&+n_2(7q+4)G_2+11n_3G_1+11n_4+2(G_1+N).
\end{aligned}
\]
For \(q\ge4\), these six terms are bounded above, respectively, by
\[
7q^{21},\quad14q^{21},\quad6q^{21},
\quad q^{21},\quad q^{21},\quad q^{21}.
\]
For the second bound, the leading terms cancel:
\[
\begin{aligned}
NG_3(3q^3+4q^2+4q)-q^{16}v
&\le3q^7(G_3-q^{15})+4q^6G_3+4q^5G_3\\
&\le14q^{21}.
\end{aligned}
\]
Therefore
\[
0\le B\le32q^{21}.
\]

Now set \(q=2^{11}\). The bounds become
\[
A\ge2^{241},\qquad C\ge2^{230},\qquad B\le2^{236}.
\]
Thus the gamma polynomial has the exact discriminant certificate
\[
\boxed{
B^2-4AC
\le2^{472}-2^{473}
=-2^{472}<0.
}
\]

Finally, for real \(x\ne-1\),
\[
H_M^*(x)
=(1+x)^4
\left[
A+B\frac{x}{(1+x)^2}
+C\left(\frac{x}{(1+x)^2}\right)^2
\right]>0,
\]
because the quadratic in brackets has positive leading coefficient and negative discriminant. At \(x=-1\), its value is \(C>0\).

Hence this degree-four dual Chow polynomial has **four non-real zeros**. The same exact bounds give counterexamples for every prime power \(q>1024\), in particular for every \(q=2^s\) with \(s\ge11\).
