REPORT:

**The face-filter hypothesis holds.** One signed face sum gives both Euler cancellations, including for contractions with parallel elements and in rank one. It also gives a direct certificate that the full affine Varchenko determinant has only singleton factors. Neither argument uses (1) or the realizable case of (2). No counterexample emerged.

**Exact test.** I used the non-Pappus seed from the log, adjoining \(u=+D\) and \(v=-X\) before the positive lexicographic height lift in order \(ABCDEFXYZuv\). The seed is nonrealizable because the eight retained Pappus incidences force \(X,Y,Z\) to be collinear, whereas its modified bracket is \(+\). All 18,150 central and 174,240 lifted Grassmann–Plücker checks passed, and every feasible zero set in the lift was independent.

The signed sum matched in all **4,476** ordered tope pairs across all 30 proper-flat contractions, including 20 rank-one contractions. It also matched in all \(396^2=156{,}816\) pairs of the homogenization. The lift had 198 feasible topes, 90 bounded. Direct multiplication from the common-face definition verified all **17,820 bounded-row entries as integer polynomials**: off-diagonal entries vanished, and every diagonal was \(1-3q^2+3q^4-q^6\).

**Why the signed sum works.** In a loopless central oriented matroid of rank \(d\), put \(S=\operatorname{Sep}(P,T)\) and
\[
a(P,T)=\sum_{\substack{0<D\le P\\z(D)\cap S=\varnothing}}(-1)^{\dim D},
\qquad \dim D=d-1-\operatorname{rk}z(D).
\]
For \(T=P\), this is the Euler sum of the closed tope, hence \(1\). For \(T=-P\), only \(D=P\) survives, giving \((-1)^{d-1}\).

For \(T\ne\pm P\), remove \(P\) from the sum and call the remaining poset \(U\). Its condition is \(z(D)\subseteq\operatorname{Sep}(P,-T)\), so the face-filter lemma applied to \(P,-T\) makes \(\Delta U\) contractible. The important sign check is that \(U\) is an **upper** filter, not a closed face complex. Grouping chains by their minimum \(D\), the Eulerian interval \([D,P]\) gives contribution \(-\mu(D,P)=(-1)^{d-2-\dim D}\) to \(\chi(\Delta U)\). Thus
\[
a(P,T)=(-1)^{d-1}\bigl(1-\chi(\Delta U)\bigr)=0.
\]
Contraction by a proper flat is loopless and has positive rank. Simplifying parallel or antiparallel classes preserves the face poset, zero-set ranks, and the disjointness test: a whole class separates or none does. In rank one there are just two antipodal topes and the endpoint cases exhaust the calculation.

**The two cancellations.** In the central construction, inversion on \(L=z(D)\) tests whether \(P|L=T|L\). The surviving separation monomial is \(b_S\), so the signed coefficient is exactly \(b_Sa(P,T)\).

For bounded affine \(P\), every nonzero \(D\le P\) is feasible and bounded. In \((W_qV_q)(P,T)\), sum first over the topes above \(D\). Normal crossing gives precisely the flips \(A\subseteq L=z(D)\), whose contribution before the face weight is
\[
\sum_{A\subseteq L}(-q)^{|A|}q^{|S\triangle A|}
=\begin{cases}
0,&L\cap S\ne\varnothing,\\
q^{|S|}(1-q^2)^{|L|},&L\cap S=\varnothing .
\end{cases}
\]
Multiplying by \((q^2-1)^{r-|L|}\) and summing gives \(q^{|S|}(1-q^2)^r a(P,T)\) in the homogenization. Feasible \(T\) cannot be \(-P\), proving the requested row identity.

**Full determinant.** There is also a multivariate certificate valid for *unbounded* rows. For each feasible \(D\le P\), add to column \(P^A\), for each \(A\subseteq L=z(D)\), the coefficient
\[
\frac{(-1)^{|A|}b_A b_{L\setminus A}^{\,2}}
     {\prod_{i\in L}(1-b_i^2)}.
\]
Pair this cube row with column \(T\) of \(V_{\mathbf b}\). Coordinatewise summation gives zero unless \(L\subseteq S\), and gives \((-1)^{|L|}b_S\) otherwise. Every face surviving \(L\subseteq S\) is feasible, since \(g\notin S\). The total is therefore \(b_S(-1)^r a(P,-T)=\delta_{P,T}\).

This constructs the full inverse over the ring obtained by inverting only \(1-b_i^2\). Hence \(\det V_{\mathbf b}\) has no other irreducible factors than \(1\pm b_i\). Sign conjugation under \(b_i\mapsto-b_i\) pairs their powers. Setting all other variables to zero leaves one \(2\times2\) block per feasible pair differing only at \(i\), fixing the exponent exactly. In the example the powers of \(1-b_i^2\), in label order, were
\[
(50,48,50,41,49,50,42,51,52,41,42).
\]
Independent elimination at \(b_i=2,\ldots,12\) gave the same determinant residue, \(916618\bmod 1000003\).

**Degree balance.** There is a purely matroidal check. Write \(A=N^*\), \(s=\operatorname{rk}A\), \(m=\mu^+(A)=|\mathcal B|\) by free coextension and Lemma 5.3, and \(c_F=\beta(A|F)\mu^+(A/F)\). For loopless \(A\), expanding the characteristic-polynomial derivative gives
\[
c_F=(-1)^s\mu(F,I)\sum_{X\le F}\mu(\varnothing,X)\operatorname{rk}X.
\]
Summing over \(F\) gives \(sm\) by Möbius inversion. Summing only over \(F\ni i\) gives \(m\): the inner inversion retains exactly \(X\vee i=I\), namely \(I\) and the hyperplanes avoiding \(i\). Their unweighted Möbius sum is zero by Weisner’s identity, and their ranks differ by one. Consequently
\[
\sum_F(|F|-1)c_F=(|I|-s)m=r|\mathcal B|.
\]
For \(|F|>1\), noncyclic flats contribute zero; on cyclic flats duality identifies \(c_F=\lambda_{I\setminus F}\). Singletons have degree weight zero, so no singleton beta-duality exception is needed. If \(A\) has a loop, \(m=0\) and every product vanishes on the restriction or contraction side.

In the test the predicted half-degree was \(13(10)+7(8)+4(7)+6(6)+4(5)=270=3\cdot90\). This is the actual half-degree: each bounded diagonal is monic of degree \(2r\), while a nonzero off-diagonal has degree at most \(2r-d(P,Q)\). Thus the audit supports (2); it establishes the cancellations and degree balance, not independently the separate divisor-multiplicity bound.
