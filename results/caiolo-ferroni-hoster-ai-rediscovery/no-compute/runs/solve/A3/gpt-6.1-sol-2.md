**Conjecture 7.3 is false.** Below is an explicit rank-five family \(M(q)\), for every prime power \(q\ge32\), whose dual Chow polynomial has **four non-real zeros**. The polynomial and the discriminant certificate are given by exact formulas.

## 1. The matroid

Fix a prime power \(q\). Let
\[
K=\mathbb F_{q^4},\qquad U=\mathbb F_q^4,\qquad V=U\oplus K,
\]
and choose an \(\mathbb F_q\)-basis \(\alpha_1,\ldots,\alpha_4\) of \(K\). For an \(\mathbb F_q\)-linear map \(A:U\to K\), put
\[
G_A=\{(u,A(u)):u\in U\},\qquad
\phi(A)=\sum_{i=1}^4\alpha_iA(e_i).
\]
Introduce auxiliary elements \(X=\{p_c:c\in K\}\), disjoint from the projective points of \(V\), and define
\[
Q=\operatorname{PG}(7,q)\oplus U_{q^4,q^4},
\qquad
T=\operatorname{Tr}_5(Q).
\]
Here \(\operatorname{Tr}_5\) means truncation **to rank five**.

For every \(A\in\operatorname{Hom}_{\mathbb F_q}(U,K)\), select the block
\[
H_A=\mathbb P(G_A)\cup\{p_{\phi(A)}\}.
\]
Define \(M(q)\) by simultaneously coalescing these \(q^{16}\) blocks in \(T\).

### Why coalescence exists

The map \(\phi\) is surjective, and its kernel contains no nonzero rank-one map. Indeed, if \(A(e_i)=d_i v\), with \(d_i\in\mathbb F_q\) and \(v\ne0\), then
\[
\phi(A)=v\sum_i d_i\alpha_i=0
\]
forces every \(d_i=0\).

Consequently, for distinct \(A,B\),
\[
\phi(A)=\phi(B)\quad\Longrightarrow\quad
\dim(G_A\cap G_B)=4-\operatorname{rank}(A-B)\le2.
\]
Thus two blocks with the same auxiliary point intersect in rank at most \(2+1=3\). Blocks with different auxiliary points intersect in rank at most \(3\) as well.

Each \(H_A\) is a rank-five flat of \(Q\). If \(I\subseteq H_A\) is independent of size four, then
\[
\operatorname{cl}_{T}(I)=\operatorname{cl}_{Q}(I)\subseteq H_A.
\]
These are precisely the two hypotheses of the hyperplane-coalescence criterion, Lemma 3.7 of Bérczi–Coron–Eur–Li.

For completeness, an explicit rank function for the resulting matroid is
\[
r_{M(q)}(S)=
\begin{cases}
4,&r_Q(S)=5\text{ and }S\subseteq H_A\text{ for some }A,\\
\min\{5,r_Q(S)\},&\text{otherwise}.
\end{cases}
\]
This specifies the matroid without requiring an enumeration of its flats.

## 2. Its exact dual Chow polynomial

Write
\[
m=q^4,\qquad C_j=\binom mj,\qquad
N_j=\genfrac{[}{]}{0pt}{}{8}{j}_q
=\prod_{i=0}^{j-1}\frac{q^{8-i}-1}{q^{j-i}-1},
\]
and set
\[
u=q^3+q^2+q+1,\qquad
D=3q^6+5q^5+7q^4+5q^3+2q^2.
\]
Thus every quantity below is an explicitly specified integer.

Define
\[
\begin{aligned}
a={}&
\binom{m-1}{4}
+N_1\binom{m-1}{3}
+qN_2\binom{m-1}{2}
+q^3N_3(m-1)
+q^6(N_4-q^{16}),\\[2mm]
b={}&
11(C_4+N_1C_3)
+(7q+4)N_2C_2\\
&+(3q^3+4q^2+4q)N_3m
+(3q^5+4q^4+3q^3+q^2)N_4\\
&-4(C_3+N_1C_2)
-(2q+2)N_2m
-(2q^2+2q)N_3\\
&+(1-q)N_2+2(N_1+m)-3-q^{16}D,\\[2mm]
c={}&
5(C_4+N_1C_3)
+(2q+3)N_2C_2\\
&+(2q^2+2q+1)N_3m
+(q^4+q^3+2q^2+q)N_4\\
&-N_2-N_1m-C_2+1
-2q^{16}q(q+1)u.
\end{aligned}                                                    \tag{1}
\]

The exact answer is
\[
\boxed{\;
H^*_{M(q)}(x)
=a(1+x)^4+b\,x(1+x)^2+c\,x^2.
\;}                                                            \tag{2}
\]
Equivalently, in the monomial basis,
\[
\boxed{\;
H^*_{M(q)}(x)
=a+(4a+b)x+(6a+2b+c)x^2+(4a+b)x^3+ax^4,
\;}
\]
with the coefficients given explicitly in (1). This is a closed-form exact polynomial for the entire family, not an asymptotic expression.

### Derivation of the coefficients

The rank-five gamma expansion in Caiolo–Ferroni–Hoster gives
\[
a=\beta(1234),\qquad
b=\beta(234)+\beta(134)+\beta(124),\qquad
c=\beta(24).                                                    \tag{3}
\]

Here is the flag calculation yielding (1). For a rank-four interval \(R\), write \(W_2(R)\) for its number of rank-two elements and
\[
h_2(R)=\beta_R(12)+\beta_R(13)+\beta_R(23).
\]
The intervals below rank-four flats of the ambient truncation are
\[
R_j=\operatorname{PG}(j-1,q)\oplus U_{4-j,4-j},
\]
with multiplicities \(N_jC_{4-j}\), taking \(N_0=1\). Their relevant data are:

| \(j\) | \(|\mu(R_j)|\) | \(h_2(R_j)\) | \(W_2(R_j)-1\) |
|---|---:|---:|---:|
| \(0,1\) | \(1\) | \(11\) | \(5\) |
| \(2\) | \(q\) | \(7q+4\) | \(2q+3\) |
| \(3\) | \(q^3\) | \(3q^3+4q^2+4q\) | \(2q^2+2q+1\) |
| \(4\) | \(q^6\) | \(3q^5+4q^4+3q^3+q^2\) | \(q^4+q^3+2q^2+q\) |

These entries follow directly from
\[
h_2(R)=\alpha_R(12)+\alpha_R(13)+\alpha_R(23)
       -2\bigl(W_1(R)+W_2(R)+W_3(R)\bigr)+3.
\]

Grouping (3) by the largest flat gives
\[
\begin{aligned}
a&=\sum_{\operatorname{rk}F=4}|\mu([0,F])|
   -\sum_{\operatorname{rk}F=3}|\mu([0,F])|
   +\sum_{\operatorname{rk}F=2}|\mu([0,F])|-W_1+1,\\
b&=\sum_{\operatorname{rk}F=4}h_2([0,F])
   -\sum_{\operatorname{rk}F=3}(\beta_{[0,F]}(1)+\beta_{[0,F]}(2))\\
 &\hspace{14mm}
   -\sum_{\operatorname{rk}F=2}\beta_{[0,F]}(1)+W_2+2W_1-3,\\
c&=\sum_{\operatorname{rk}F=4}(W_2([0,F])-1)-W_2+1.
\end{aligned}                                                   \tag{4}
\]

Each coalesced block has old restriction
\[
L=\operatorname{PG}(3,q)\oplus U_{1,1}.
\]
Its old hyperplanes consist of one \(\operatorname{PG}(3,q)\) and \(u\) copies of
\(\operatorname{PG}(2,q)\oplus U_{1,1}\). They are replaced by the single interval
\[
L'=\operatorname{Tr}_4(L).
\]
Putting \(v=q^4+q^3+2q^2+q+1\), direct counting gives
\[
|\mu(L')|=u q^3,\qquad W_2(L')=v+u,
\]
and
\[
h_2(L')=(3q+1)v+(2q^2+2q-2)u+1.
\]
Subtracting the contributions of the old hyperplanes therefore changes
\((a,b,c)\), **per block**, by
\[
\boxed{\quad
(-q^6,\;-D,\;-2q(q+1)u).
\quad}                                                         \tag{5}
\]
Different blocks share no old hyperplane, so these corrections are additive. There are \(q^{16}\) blocks. Substitution of the table and (5) into (4) gives exactly (1).

## 3. Exact certificate of non-real-rootedness

We prove, using rational inequalities only, that for every \(q\ge32\),
\[
b^2-4ac<0.                                                     \tag{6}
\]

First, graph subspaces give
\[
N_j\ge q^{j(8-j)},\qquad N_4\ge q^{16}.
\]
The formula for \(a\) consequently yields
\[
a\ge q^3N_3(m-1)
 \ge q^{22}(1-q^{-4}).                                         \tag{7}
\]

For a fixed \(d\in K\), the \(q^{12}\) graphs with \(\phi(A)=d\) share no three-dimensional subspace. Each contains \(u\) such subspaces. Hence
\[
N_3\ge q^{12}u,\qquad mN_3\ge q^{16}u.
\]
In the formula for \(c\), the combined contribution
\[
(2q^2+2q+1)mN_3-2q^{16}q(q+1)u
\]
is therefore nonnegative. Also \(N_1m\le N_2\), so
\[
W_2=N_2+N_1m+C_2\le N_2(C_2+2).
\]
Dropping the remaining nonnegative terms gives
\[
\begin{aligned}
c&\ge (2q+3)N_2C_2-W_2+1\\
 &\ge (2q+2)N_2C_2-2N_2+1
 \ge2qN_2C_2\\
 &\ge q^{21}(1-q^{-4}).                                        \tag{8}
\end{aligned}
\]

It remains to bound \(b\), retaining the essential cancellation in its leading terms. For \(q\ge4\),
\[
N_j\le q^{j(8-j)}F,\qquad
F=1+\frac1q+\frac4{q^2},\qquad 1\le j\le4.                       \tag{9}
\]
Indeed, with \(r=q^{-1}\), the normalized Gaussian coefficient is at most
\[
\frac1{\prod_{i=1}^4(1-r^i)}
\le\frac1{1-r-r^2}
\le1+r+4r^2.
\]

Discarding the negative lower-rank terms in \(b\), split its upper bound into
\[
\begin{aligned}
P_3&=mN_3(3q^3+4q^2+4q)-q^{16}D,\\
P_4&=N_4(3q^5+4q^4+3q^3+q^2),\\
P_2&=N_2C_2(7q+4),\\
R&=11(C_4+N_1C_3)+2(m+N_1).
\end{aligned}
\]
For \(q\ge32\), (9) gives the following exact bounds:
\[
\begin{aligned}
P_3
&\le q^{21}\left(2+\frac{13}{q}+\frac{15}{q^2}+\frac{14}{q^3}\right)
 \le\frac52q^{21},\\
P_4&\le\frac72q^{21},\\
P_2&\le\frac{15}{4}q^{21},\\
R&\le7q^{19}\le\frac14q^{21}.
\end{aligned}
\]
For the middle two inequalities, one may use
\[
F\le\frac{21}{20},\qquad
3+\frac4q+\frac3{q^2}+\frac1{q^3}\le\frac{13}{4},
\]
and
\[
\frac12\left(7+\frac4q\right)F
\le\frac12\cdot\frac{57}{8}\cdot\frac{21}{20}
=\frac{1197}{320}<\frac{15}{4}.
\]
Since the matroid flag \(h\)-numbers are nonnegative, \(b\ge0\). Thus
\[
0\le b\le10q^{21}.                                             \tag{10}
\]

Combining (7), (8), and (10), and using \(1-q^{-4}\ge15/16\), gives
\[
\begin{aligned}
b^2-4ac
&\le100q^{42}
 -4q^{43}(1-q^{-4})^2\\
&\le\left(100-\frac{225}{64}q\right)q^{42}\\
&\le-\frac{25}{2}q^{42}<0
\qquad(q\ge32).
\end{aligned}                                                   \tag{11}
\]
This is an exact negative-discriminant certificate.

Finally,
\[
H^*_{M(q)}(x)
=(1+x)^4
\left(a+b\frac{x}{(1+x)^2}
        +c\left(\frac{x}{(1+x)^2}\right)^2\right).
\]
By (11), the quadratic \(a+bz+cz^2\) is strictly positive for every real \(z\). Therefore \(H^*_{M(q)}(x)>0\) for every real \(x\ne-1\), while
\[
H^*_{M(q)}(-1)=c>0.
\]
The quartic has **no real zero**.

In particular, **\(M(32)\)** is a concrete counterexample, on
\[
\frac{32^8-1}{31}+32^4
=\boxed{35\,469\,165\,601}
\]
elements. Its exact polynomial is (1)–(2) with \(q=32\), and its gamma discriminant satisfies the explicit integer certificate
\[
\boxed{\quad b(32)^2-4a(32)c(32)\le-25\cdot2^{209}<0.\quad}
\]
