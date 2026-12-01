**Conjecture 7.3 is false.** The rank-five matroid \(M_{32}\) constructed below has a dual Chow quartic with **no real zeros**. The construction gives an infinite family: its three dual \(\gamma\)-coefficients have respective leading terms \(q^{22},\frac{17}{2}q^{21},q^{21}\). Thus the discriminant of the \(\gamma\)-polynomial is eventually negative. An exact integer certificate for \(q=32\) is given below.

### The matroid

Let \(q\) be a prime power, \(U=\mathbb F_q^4\), and \(K=\mathbb F_{q^4}\), viewed as a four-dimensional \(\mathbb F_q\)-space. Write \(P_d=\mathrm{PG}(d-1,q)\), \(B_b=U_{b,b}\) for the free matroid on \(b\) elements, and \(\mathrm{Tr}_r\) for truncation **to** rank \(r\). Start with
\[
T=\mathrm{Tr}_5(P_8\oplus B_N),\qquad N=q^4,
\]
where \(P_8\) is on the projective points of \(U\oplus K\), and the free elements are \(p_z\), one for each \(z\in K\).

Fix bases \(e_1,\ldots,e_4\) of \(U\) and \(\alpha_1,\ldots,\alpha_4\) of \(K\). For every \(\mathbb F_q\)-linear map \(A:U\to K\), set
\[
\phi(A)=\sum_{i=1}^4\alpha_i A(e_i),\qquad
H_A=\mathbb P(\operatorname{graph}A)\cup\{p_{\phi(A)}\}.
\]
Define \(M_q\) by **coalescing all \(q^{16}\) blocks \(H_A\)** in \(T\).

To verify that these blocks give a matroid, notice that \(\ker\phi\) contains no rank-one map: if \(A(e_i)=c_i v\) with \(v\ne0\) and \(c_i\in\mathbb F_q\), then \(\phi(A)=0\) forces every \(c_i=0\). Thus distinct maps of the same color \(\phi(A)\) have graphs meeting in dimension at most two. Their blocks share one auxiliary point, so meet in rank at most three. Blocks of different colors share no auxiliary point and also meet in rank at most three. Finally, each block is a rank-five flat *before* truncation, so it contains the closure in \(T\) of each of its independent four-element subsets. These are precisely the hypotheses of Bérczi–Coron–Eur–Li, Lemma 3.7. Hence \(M_q\) has rank five, retains every flat of rank at most three, and replaces the old hyperplanes contained in each block by that block.

### Exact dual Chow polynomial

Write \(G_j={8\brack j}_q\), \(p={4\brack3}_q=q^3+q^2+q+1\), and \(D(d,b)=\mathrm{Tr}_4(P_d\oplus B_b)\), taking \(P_0\) to be empty. The hyperplane restrictions of \(M_q\) and their multiplicities are:
   
| Restriction \(D(d,b)\) | Multiplicity \(m_{d,b}\) |
|---|---:|
| \(D(4,0)\) | \(G_4-q^{16}\) |
| \(D(4,1)\) | \(q^{16}\) |
| \(D(3,1)\) | \(NG_3-q^{16}p\) |
| \(D(2,2)\) | \(\binom N2G_2\) |
| \(D(0,4)=B_4\) | \(\binom N3G_1+\binom N4\) |

Indeed, each block absorbs its geometric hyperplane and the \(p\) old hyperplanes formed by a geometric three-space in its graph together with its auxiliary point. No old hyperplane is absorbed twice. Hyperplanes with at least two auxiliary points are unchanged.

The following closed formula gives the quartic exactly for every \(q\). To state its coefficients, put
\[
P={d\brack1}_q,\quad L={d\brack2}_q,\quad J={d\brack3}_q,\qquad
w=P+b,\quad u=bP+\binom b2,\quad v=bL,\quad s=\binom b2P+\binom b3,
\]
where an out-of-range Gaussian binomial is zero. Define
\[
V(d,b)=
\begin{pmatrix}
-1+w-qL-u+q^3J+qv+s\\
3-2w+(q-1)L+2(q^2+q)J+2(q+1)v+4s\\
L+u-1
\end{pmatrix}.
\]
Then the answer is
\[
\boxed{\displaystyle
H^*_{M_q}(t)=g_0(1+t)^4+g_1t(1+t)^2+g_2t^2,\qquad
\begin{pmatrix}g_0\\g_1\\g_2\end{pmatrix}
=\sum_{(d,b)\text{ in table}}m_{d,b}V(d,b)-V(8,N).}
\tag{1}
\]
In particular, (1) involves only ordinary and Gaussian binomial coefficients in the field size, with no recursively specified matroid invariants.

Here is the derivation. By Caiolo–Ferroni–Hoster, Theorem 4.9, in rank five the three coefficients are
\[
g_0=\beta(1234),\qquad
g_1=\beta(234)+\beta(134)+\beta(124),\qquad
g_2=\beta(24).
\]
For \(S\subseteq\{1,2,3\}\), flag inclusion–exclusion gives
\[
\beta_{M_q}(S\cup\{4\})
=\sum_{H\text{ hyperplane}}\beta_{M_q|H}(S)-\beta_{D(8,N)}(S).
\]
The subtraction is for flags without a rank-four flat: ranks one through three are unchanged by coalescence.

It remains to check that \(V(d,b)\) equals
\((\beta(123),\,\beta(12)+\beta(13)+\beta(23),\,\beta(2))\) for \(D(d,b)\). There are \(w\) points; the rank-two flats consist of \(L\) projective lines and \(u\) two-point lines. The rank-three flats consist of \(J\) projective planes, \(v\) projective lines plus a coloop, and \(s\) Boolean triples. Their respective absolute Möbius numbers are \(q^3,q,1\), giving the first coordinate by Möbius recursion. For the second coordinate, count comparable pairs of proper flats, subtract twice the number of proper nonempty flats, and add three. Each of the three rank-three types contains respectively \(2(q^2+q+1),\,2(q+2),\,6\) points and lines in total. This gives the displayed second coordinate. The third is simply the number of lines minus one.

### Exact non-real-rootedness certificate

At \(q=32\), the Gaussian integers needed in (1) are
\[
G_1=35\,468\,117\,025,\quad
G_2=1\,074\,791\,425\cdot1\,108\,378\,657,\quad
G_3=32\,769G_2,\quad
G_4=\frac{1\,082\,401G_3}{33\,825}.
\]
Substitution into (1) gives the following **integer quotients**:
\[
\left(
\left\lfloor\frac{g_0}{32^{22}}\right\rfloor,\ 
\left\lfloor\frac{g_1}{32^{21}}\right\rfloor,\ 
\left\lfloor\frac{g_2}{32^{21}}\right\rfloor
\right)=(1,9,1).
\]
Consequently
\[
g_1^2<100\cdot32^{42}
<128\cdot32^{42}
\le 4g_0g_2.
\]
The quadratic form \(g_0X^2+g_1XY+g_2Y^2\) is therefore positive definite. Taking \(X=(1+t)^2\) and \(Y=t\), which never vanish simultaneously, proves \(H^*_{M_{32}}(t)>0\) for every real \(t\). **All four zeros are non-real.**

The same calculation explains the family: in (1) the coalesced hyperplanes contribute \(q^{22}\) to the leading term of \(g_0\) and \(5q^{21}\) to that of \(g_1\). The hyperplanes of type \(D(2,2)\) have multiplicity \(\frac12q^{20}+O(q^{19})\) and vector \((q,7q+4,2q+3)\); they supply the remaining \(\frac72q^{21}\) in \(g_1\) and the leading \(q^{21}\) in \(g_2\). Thus \(g_1^2-4g_0g_2=-4q^{43}+O(q^{42})\), so every sufficiently large prime power gives a counterexample as well.
