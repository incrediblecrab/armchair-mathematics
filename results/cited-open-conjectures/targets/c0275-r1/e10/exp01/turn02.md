REPORT:

The corank lower bound holds over the residue field at both \(b_J=1\) and \(b_J=-1\). The lifted null rows have an explicit nonsingular minor supported entirely on unbounded topes. This gives a direct divisor proof of (2) under normal crossing, without realizability or formula (1). I found no counterexample.

**Exact computation.** I tested the non-Pappus orientation obtained from the supplied \(A,\ldots,Z\) coordinates by changing the increasing bracket \(XYZ\) from zero to \(+\), adjoining \(a=+A,\ b=-A\), and taking the positive lexicographic height lift in order \(ABCDEFXYZab\). All 18,150 central and 174,240 lifted Grassmann–Plücker sign checks passed. Every feasible cocircuit had three independent zeros. There were 190 feasible topes, 106 unbounded and 84 bounded.

The table gives results modulo \(1000003\); each entry held separately at **both** signs. The full feasible matrix was nonsingular in all 20 reductions.

| \(K\) | Predicted corank | Actual unbounded corank | Lifted minor determinant | Off-tope columns interpolated |
|---|---:|---:|---:|---:|
| \(\varnothing\) | 13 | 13 | 680072 | 48 |
| \(Aab\) | 6 | 6 | 567376 | 14 |
| \(DEF,BDX,CDY,CEZ,BFZ\), each | 1 | 1 | 1 | 0 |
| \(ABCab,AEXab,AFYab\), each | 3 | 3 | 1 | 0 |

All 3,496 integer face-filter coefficients matched **before** reduction. Independently, building \(S_2\) from its common-face definition gave the exact integer
\[
\det S_2=1398101^{13}\,21845^{11}\,1365^9,
\]
as predicted by \([11]_{q^2}^{13}[8]_{q^2}^{11}[6]_{q^2}^{9}\) at \(q=2\). The predicted and face-leading degrees in \(q\) were both 504.

**Residue-field calculation.** Fix \(K\), let \(O=\mathcal N/K\) be the oriented contraction on \(J\), \(d=\operatorname{rk}O\), and \(\eta=(-1)^{d-1}\). Work in the fraction field of \(\mathbb Q[\mathbf b]/(1-\sigma b_J)\). For every proper \(L\subsetneq J\), \(V(O|L)\) is invertible there: its determinant has constant term one and omits a variable of \(J\), so cannot vanish identically on the divisor.

For a central tope \(p\), define \(h_p\) by summing over nonzero covectors \(D\le p\). With \(L=z(D)\), take row \(p|L\) of \(V(O|L)^{-1}\), place its entries on the topes that agree with \(D\) outside \(L\), and multiply by \((-1)^{d-1-\operatorname{rk}L}\). Against a central tope column \(t\), local inversion leaves
\[
(h_pV)_t=b_{\operatorname{Sep}(p,t)}
 \sum_{\substack{0<D\le p\\t|L=p|L,\ L=z(D)}}
 (-1)^{d-1-\operatorname{rk}L}.
\]
At \(t=p\) the sum is one by the face Euler relation. At \(t=-p\) only \(D=p\) survives, with sign \(\eta\). Otherwise the proper faces in the sum form the contractible face filter for \(p,-t\): the condition is \(z(D)\subseteq\operatorname{Sep}(p,-t)\). Grouping chains by their minimum \(D\) gives Euler contribution \((-1)^{\operatorname{rk}L-1}\), since \([D,p]\) is Eulerian. Thus adding \(D=p\) makes the signed sum zero. This fixes the sign:
\[
h_pV=e_p+\eta b_J e_{-p},\qquad k_p:=h_p-\eta\sigma h_{-p},\qquad k_pV=0.
\]

**The unbounded-column minor.** Choose \(e\in J\), let \(T_+\) be the \(e\)-positive topes of \(O\), and let \(P\) be its \(\beta(O)\) bounded decone topes. For \(p\in P\), every nonzero \(D\le p\) has \(D(e)=+\). Hence \(h_p\) is supported on \(T_+\), and \(h_{-p}\) on its negative. Restricting the displayed identity to positive columns gives
\[
(k_p(t))_{p,t\in P}=\bigl(V(T_+,T_+)^{-1}\bigr)^{P}=:C .
\]
This particular minor is nonsingular over the residue field: it is independent of \(b_e\) and becomes the identity at \(b_i=0\) for \(i\in J\setminus\{e\}\). This tests a rational function of the independent remaining variables, not a specialization of \(b_J\) to zero.

Now take the local affine restriction \(A=\mathcal M|(K\cup\{g\})\), with bounded and unbounded topes \(B_A,U_A\). By free coextension and Lemma 5.3, \(|B_A|=\mu^+((N|K)^*)\). In column order \(B_A,U_A\) form the rows
\[
\alpha=\bigl[I\ \big|\ -V_A[B_A,U_A]V_A[U_A,U_A]^{-1}\bigr].
\]
The inverse uses only \(K\)-variables, and \(\alpha V_A\) vanishes on \(U_A\). Every pair \((t,a)\) of a central tope of \(O\) and a feasible tope of \(A\) is an **unbounded** full tope: compose the infinity covector supported on \(J\) with signs \(t\) with an extension of \(a\). Put \(k_p\otimes\alpha_y\) on these coordinates and zero elsewhere. On the explicit columns \(P\times B_A\), the lifted minor is
\[
C\otimes I_{|B_A|}.
\]
Its rank is exactly \(\lambda_K=\beta(N/K)\mu^+((N|K)^*)\).

**Annihilation outside the product coordinates.** Pairing a lifted row with an unbounded column \(x\) factors into its \(J\)- and \(K\)-pairings. If \(x|K\in U_A\), the latter vanishes. Otherwise every infinity covector below \(x\) vanishes on \(K\), by local boundedness. Choose a nonzero such covector \(D\); on \(J\) it agrees with \(x\) outside a proper zero set \(L\). For local topes \(u\) of \(O|L\), solve
\[
V(O|L)c=\bigl(b_{\operatorname{Sep}(u,x|L)}\bigr)_u .
\]
The columns indexed by the genuine central topes \(D\circ u\), combined with coefficients \(c_u\), give the column for the sign pattern \(x|J\): in each row the separation monomial outside \(L\) factors out, leaving exactly this linear system. Thus \(k_p\) kills that column **even when \(x|L\) is not a tope**. This proves the claimed corank over the generic residue field, rather than inferring it from the finite-field tests.

**Why the bound forces (2).** Corank \(\lambda_K\) at a prime implies determinant order at least \(\lambda_K\) there by elimination over the local DVR. Multiply the distinct primes \(1\pm b_J\) **before** specializing. Corollary 6.7 makes the full \(V\) invertible after inverting only \(1-b_i^2\); Jacobi therefore transfers the divisibility from \(\det V_U\) to \(\det((V^{-1})^{\mathcal B})\) in that localization. At \(b_i=q\), Corollary 6.8 transfers it to \(\det S_q\). Each \([|J|]_{q^2}\) is coprime to \(1-q^2\), so the entire predicted product divides \(\det S_q\) in \(\mathbb Q[q]\). No pairwise coprimality of the specialized \(q\)-numbers is needed.

For the degree, the element-weight balance cited in §4, applied to \(i\) and \(g\), gives \(w_{\{i\}}=\sum_{K:i\notin K}\lambda_K\) by Lemma 5.4. Summing over \(i\) and applying the **oriented-matroid** form of Corollary 4.1 yields
\[
\sum_K (|I\setminus K|-1)\lambda_K=r|\mathcal B|.
\]
Finally each bounded diagonal entry is monic of degree \(2r\); a nonzero off-diagonal entry has degree at most \(2r-d(P,Q)\), because every common face has independent zero set containing the separators. Only the identity permutation contributes the leading term. Thus divisor and determinant are monic of the same degree, forcing equality.
