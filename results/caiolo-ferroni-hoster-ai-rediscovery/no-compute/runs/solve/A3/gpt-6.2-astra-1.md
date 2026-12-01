**Conjecture 7.3 is false.** The rank-five matroid constructed below has a dual Chow polynomial of degree four with **no real zeros**.

### The matroid

Take \(q=256\), let \(U=\mathbb F_q^4\), and let \(K=\mathbb F_{q^4}\), viewed as a four-dimensional \(\mathbb F_q\)-space. Write \(P(W)\) for the projective points of a vector space \(W\). Start with the projective-geometry matroid on \(P(U\oplus K)\), adjoin \(m=q^4\) coloops \(p_z\) indexed by \(z\in K\), and truncate to rank five. Call the result \(M_0\).

Fix a basis \(\alpha_1,\dots,\alpha_4\) of \(K\) over \(\mathbb F_q\). For every \(\mathbb F_q\)-linear map \(A:U\to K\), put
\[
G_A=\{(u,A(u)):u\in U\},\qquad
s(A)=\sum_{i=1}^4\alpha_i A(e_i).
\]
Obtain \(M\) from \(M_0\) by hyperplane coalescence along the \(q^{16}\) blocks
\[
H_A=P(G_A)\cup\{p_{s(A)}\}.
\]

Here is why the coalescence exists. Each block is a rank-five flat before truncation, so it is a proper spanning set in \(M_0\) and contains the closure of each of its independent four-element subsets. Also, \(\ker s\) contains no rank-one map: if \(D(e_i)=c_i v\) with \(v\ne0\) and \(c_i\in\mathbb F_q\), then \(s(D)=0\) forces \(\sum_i c_i\alpha_i=0\), hence \(D=0\). Thus distinct maps of the same color \(s(A)\) have graphs intersecting in dimension at most two. Their blocks intersect in rank at most three, even counting the shared auxiliary point. Blocks of different colors share no auxiliary point and their graphs intersect in dimension at most three. These are precisely the hypotheses of Bérczi–Coron–Eur–Li, Lemma 3.7. In particular, \(M\) has rank five and its flats of ranks at most three are unchanged.

### Exact dual Chow polynomial

Write
\[
H_M^*(x)=a(1+x)^4+b\,x(1+x)^2+c\,x^2.
\]
The three coefficients are the following integers, written in hexadecimal:
```text
a = 0x010284_8733de8b_3d87afd7_962b7ed5_9fd5aaff_c0000000
b = 0x0893_a81580e9_bd774910_6dc259f7_9d5f842c_40000000
c = 0x0103_896746a8_3a389065_f9df01a5_1012b6da_c3010000
```

To derive them, abbreviate rank sets by juxtaposition. The rank-five specialization of Caiolo–Ferroni–Hoster, Theorem 4.9, gives
\[
(a,b,c)=
\bigl(\beta_M(1234),\
\beta_M(234)+\beta_M(134)+\beta_M(124),\
\beta_M(24)\bigr).
\]
The useful feature is that **every rank set here contains \(4\)**. For \(T\subseteq\{1,2,3\}\), flag inclusion–exclusion therefore gives
\[
\beta_M(T\cup\{4\})
=\sum_{H\text{ hyperplane of }M}\beta_{M|H}(T)
 -\beta_{\operatorname{Tr}_4 M}(T).
\]
Indeed, a flag required to contain rank four has a unique terminal hyperplane; the terms omitting rank four give the subtraction.

Let \(v(d,n)\) denote the triple
\[
\bigl(\beta(123),\ \beta(23)+\beta(13)+\beta(12),\ \beta(2)\bigr)
\]
for the rank-four truncation of a rank-\(d\) projective geometry plus \(n\) coloops. Put \(D_i={d\brack i}_q\), the Gaussian binomial coefficient, taken as zero for \(i>d\), and set
\[
X=D_1+n,\qquad Y=nD_1+\binom n2,\qquad Z=\binom n2D_1+\binom n3.
\]
Then the explicit integer formula is
\[
v(d,n)=
\begin{pmatrix}
-1+X-qD_2-Y+q^3D_3+qnD_2+Z\\
3-2X+(q-1)D_2+2q(q+1)D_3+2(q+1)nD_2+4Z\\
D_2+Y-1
\end{pmatrix}.
\]
For the first entry, \(\beta(123)\) is the rank-four Möbius number: the absolute Möbius sums in ranks one, two, three are respectively \(X,\ qD_2+Y,\ q^3D_3+qnD_2+Z\). For the second entry, if \(c_j\) counts \(j\)-element chains of proper nonempty flats, the answer is \(c_2-2c_1+3\). A rank-three flat is a projective plane, a projective line plus a coloop, or a Boolean rank-three flat; these contain respectively \(2(q^2+q+1),\,2(q+2),\,6\) points and lines combined. Counting the two-element chains by their upper flat gives the displayed entry. The last entry is the number of rank-two flats minus one.

For the substitution, put \(L_i={8\brack i}_q\), \(t=q^{16}\). The hyperplane contributions are:

| Hyperplane restriction | Multiplicity |
|---|---:|
| \(v(4,0)\): unchanged projective hyperplane of rank four | \(L_4-t\) |
| \(v(4,1)\): coalesced block | \(t\) |
| \(v(3,1)\): projective plane plus one auxiliary point | \(mL_3-t{4\brack 3}_q\) |
| \(v(2,2)\): projective line plus two auxiliary points | \(\binom m2 L_2\) |
| \(v(0,4)\): Boolean hyperplane | \(\binom m3 L_1+\binom m4\) |

Indeed, each block replaces one old pure geometric hyperplane and precisely \({4\brack3}_q\) old hyperplanes consisting of a plane and its assigned auxiliary point. No old hyperplane is removed twice. The proper flats inside the new block are those of a rank-four truncation, explaining its \(v(4,1)\) contribution.

Thus the exact calculation yielding the hexadecimal integers above is
\[
\begin{aligned}
(a,b,c)={}&(L_4-t)v(4,0)+t\,v(4,1)
 +(mL_3-t{4\brack3}_q)v(3,1)\\
&+\binom m2 L_2\,v(2,2)
 +\left(\binom m3 L_1+\binom m4\right)v(0,4)-v(8,m).
\end{aligned}
\]
The last term uses the fact that coalescence preserved all flats of ranks at most three.

### Certificate

Since \(q=256\), the leading hexadecimal bytes give the exact bounds
\[
a>q^{22},\qquad 0<b<9q^{21},\qquad c>q^{21}.
\]
Consequently \(b^2<81q^{42}<4q^{43}<4ac\). The quadratic \(a+bu+cu^2\) is therefore strictly positive for every real \(u\). For real \(x\ne-1\), taking \(u=x/(1+x)^2\) gives
\[
H_M^*(x)=(1+x)^4(a+bu+cu^2)>0.
\]
At \(x=-1\) its value is \(c>0\). Thus all four zeros of this dual Chow polynomial are non-real.
