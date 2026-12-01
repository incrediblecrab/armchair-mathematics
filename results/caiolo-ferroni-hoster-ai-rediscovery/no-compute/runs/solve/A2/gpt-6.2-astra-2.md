**Conjecture 7.3 is false.** The rank-five matroid constructed below has a dual Chow polynomial of degree four with **no real zeros**.

**Construction.** Take \(q=256\), \(K=\mathbb F_{q^4}\), \(U=\mathbb F_q^4\), and \(V=U\oplus K\). Write \(P(W)\) for the projective points of an \(\mathbb F_q\)-space \(W\). Start with the matroid
\[
Q=\mathrm{PG}(7,q)\oplus U_{m,m},\qquad m=q^4,
\]
on \(P(V)\) together with \(m\) auxiliary points \(\{p_z:z\in K\}\).

Fix a basis \(\alpha_1,\ldots,\alpha_4\) of \(K\) over \(\mathbb F_q\), and let \(e_1,\ldots,e_4\) be the standard basis of \(U\). For each \(\mathbb F_q\)-linear map \(A:U\to K\), define
\[
\phi(A)=\sum_{i=1}^4\alpha_i A(e_i),\qquad
G_A=\{(u,A(u)):u\in U\},\qquad
H_A=P(G_A)\cup\{p_{\phi(A)}\}.
\]
Define the bases of \(M\) to be the independent five-element sets of \(Q\) **not contained in any \(H_A\)**. This is a rank-five version of the hyperplane coalescence construction in the second paper.

Here is a direct check that it defines a matroid. Each \(H_A\) is a rank-five flat of \(Q\), and two distinct blocks meet in rank at most three. Indeed, if their auxiliary points differ, their graphs meet in dimension at most three. If their auxiliary points agree, then \(A-A'\) is a nonzero map in \(\ker\phi\), which contains no rank-one map: for \(D(e_i)=c_i v\) with \(v\ne0\) and \(c_i\in\mathbb F_q\), the equality \(\phi(D)=0\) forces \(\sum_i c_i\alpha_i=0\), hence \(D=0\). Thus in this case the graphs meet in dimension at most two.

Consequently, an independent four-set \(I\) of \(Q\) lies in at most one block. The points that fail to extend \(I\) to a basis of \(M\) form exactly that block if it exists, and \(\operatorname{cl}_Q(I)\) otherwise. Both sets are proper and neither contains a retained basis. This proves basis exchange, shows that all independent four-sets extend, and identifies the hyperplanes of \(M\). Flats of ranks at most three are unchanged.

**Exact polynomial.** Write
\[
H_M^*(x)=a(1+x)^4+b\,x(1+x)^2+c\,x^2.
\]
The three integers are given here in hexadecimal, with bytes separated so that the size comparison below can be read directly:
```text
a = 0x1_02_84_87_33_de_8b_3d_87_af_d7_96_2b_7e_d5_9f_d5_aa_ff_c0_00_00_00
b = 0x8_93_a8_15_80_e9_bd_77_49_10_6d_c2_59_f7_9d_5f_84_2c_40_00_00_00
c = 0x1_03_89_67_46_a8_3a_38_90_65_f9_df_01_a5_10_12_b6_da_c3_01_00_00
```

To derive them, abbreviate rank sets by strings of digits. The dual flag-\(h\) formula (Caiolo–Ferroni–Hoster, Theorem 4.9) in rank five gives
\[
a=\beta_M(1234),\qquad
b=\beta_M(234)+\beta_M(134)+\beta_M(124),\qquad
c=\beta_M(24).
\]
All five flag entries involve rank four, so they can be computed by grouping flags by their hyperplane. Specifically, for \(S\subseteq\{1,2,3\}\), flag inclusion-exclusion gives
\[
\beta_M(S\cup\{4\})
=\sum_{H\text{ hyperplane}}\beta_{M|H}(S)
 -\beta_{\operatorname{Tr}_4(Q)}(S),
\]
where \(\operatorname{Tr}_4\) means truncation **to** rank four. The subtracted term counts the flags not using rank four, where \(M\) and \(Q\) agree.

Put \(g_{di}={d\brack i}_q=\prod_{j=0}^{i-1}(q^{d-j}-1)/(q^{i-j}-1)\), with \(g_{di}=0\) for \(i>d\). Let \(J(d,s)\) denote the rank-four truncation of the direct sum of a rank-\(d\) projective geometry and \(s\) coloops, taking the geometry to be empty for \(d=0\). The hyperplane restrictions \(M|H\) have the following types:
  
| Type \(J(d,s)\) | Multiplicity \(n_{d,s}\) |
|---|---:|
| \(J(4,0)\) | \(g_{84}-q^{16}\) |
| \(J(4,1)\) | \(q^{16}\) |
| \(J(3,1)\) | \(m g_{83}-q^{16}g_{43}\) |
| \(J(2,2)\) | \(\binom m2 g_{82}\) |
| \(J(0,4)\) | \(\binom m3 g_{81}+\binom m4\) |

Indeed, there are \(q^{16}\) maps \(A\). Each block replaces one geometric four-space and the \(g_{43}\) old hyperplanes consisting of a three-subspace of \(G_A\) together with \(p_{\phi(A)}\). No old hyperplane is replaced twice. Those containing at least two auxiliary points are unaffected.

For the arithmetic, define
\[
T(d,s)=\bigl(\beta_J(123),\ \beta_J(12)+\beta_J(13)+\beta_J(23),\ \beta_J(2)\bigr),
\qquad J=J(d,s).
\]
The following closed formula gives all three entries. Set
\[
p=g_{d1}+s,\quad L=g_{d2},\quad L'=s g_{d1}+\binom s2,\quad
u=g_{d3},\quad v=s g_{d2},\quad w=\binom s2g_{d1}+\binom s3.
\]
Then
\[
T(d,s)=
\begin{pmatrix}
-1+p-qL-L'+q^3u+qv+w\\
3-2p+(q-1)L+2(q^2+q)u+2(q+1)v+4w\\
L+L'-1
\end{pmatrix}.
\]
Here \(L,L'\) count geometric and two-point lines. The three plane types counted by \(u,v,w\) have respectively \(q^2+q+1,\ q+2,\ 3\) points and the same numbers of lines; their absolute Möbius numbers are \(q^3,q,1\). Thus the first entry follows by Möbius recursion, the second by summing flag inclusion-exclusion over the three rank pairs, and the third is the number of lines minus one. Substituting \(q=256,\ m=q^4\) in
\[
(a,b,c)^{\mathsf T}=\sum_{d,s} n_{d,s}\,T(d,s)-T(8,m)
\]
gives the integers displayed above.

**Root certificate.** Since \(q=256\), the displayed bytes give \(a\ge q^{22}\), \(0<b<9q^{21}\), and \(c\ge q^{21}\). In particular,
\[
b^2-4ac < (81-4q)q^{42}=-943q^{42}<0.
\]
So \(a+bt+ct^2>0\) for every real \(t\). For real \(x\ne-1\), substitute \(t=x/(1+x)^2\) and multiply by \((1+x)^4\) to obtain \(H_M^*(x)>0\). At \(x=-1\), \(H_M^*(-1)=c>0\) as well. Hence all four zeros of this dual Chow polynomial are non-real.
