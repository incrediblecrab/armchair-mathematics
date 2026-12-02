**The proposed \(t=13\) quotient cannot exist.** This rules out the only integral value of \(t\) for which distance 9 beats distance 10 in the \((d,k)=(11,33)\) search. It does not rule out irrational \(t\), and I do not know a realized counterexample to the endpoint conjecture.

**1. Generalized odd graphs and their bipartite doubles.** Classical diameter-five, odd-girth-eleven controls are \(C_{11}\), the odd graph \(KG(11,5)\), and the folded 11-cube. Their valencies are \(2,6,11\), respectively, not 33. Brouwer, Cohen and Neumaier’s *Distance-Regular Graphs* (1989) is a source for these families and the intersection-array feasibility tests.

Here is the obstruction at valency 33. By reflection in the double, distance 9 beats distance 10 precisely when
\[
81(1+t/33)>100\left(1+\frac{t^2-33}{33\cdot32}\right)
\quad\Longleftrightarrow\quad (25t-324)^2<201.
\]
Thus 13 is the only integral candidate. Suppose \(t=13\), and let \(L\) be the quotient’s six-layer intersection matrix. Its symmetrized principal block on layers \(2,3,4\) has least eigenvalue \(-\sqrt{(33-c_2)c_3+(33-c_3)c_4}\). Interlacing therefore gives
\[
169\ge (33-c_2)c_3+(33-c_3)c_4.
\]
Using the stated Hoffman bound \(c_2\le c_5\le13\), if \(c_4\ge5\) the right side is at least \(20c_3+5(33-c_3)\ge180\). Hence \(1\le c_2\le c_3\le c_4\le4\).

Now the integer layer size \(k_5\) satisfies
\[
k_5c_2c_3c_4c_5=33\cdot32(33-c_2)(33-c_3)(33-c_4).
\]
The right side is nonzero modulo 13, so \(13\nmid c_5\). But tridiagonal expansion gives
\[
\det L=-33(33-c_2)c_3(33-c_4)c_5\not\equiv0\pmod{13},
\]
contradicting the eigenvalue \(-13\).

For the remaining **irrational** candidates, the standard multiplicity test can be done without rounding or even isolating roots. Put \(F=\det(xI-L)\), let \(H\) be its layer-zero principal cofactor, and put \(n=\sum k_i\). For each irreducible factor \(f\mid F\) over \(\mathbb Q\), require a positive integer \(m_f\) with \(nH\equiv m_fF'\pmod f\). This follows because the residue of the layer-zero resolvent \(H/F\) at an eigenvalue is its multiplicity divided by \(n\).

**2. Twisted-building flags.** Tits’s *Buildings of Spherical Type and Finite BN-Pairs* (1974) and the finite \(BN\)-pair Hecke algebra give the relevant construction. A useful normalization check for \(^{2}E_6(q)\) is that a double coset \(D=W_JwW_J\) has **flag valency**
\[
\frac{\sum_{v\in D}q_v}{\sum_{v\in W_J}q_v},
\]
where \(q_v\) is the product of the panel parameters along a reduced word. After this normalization, for the symmetric move \(R=D\cup D^{-1}\), the entry \((A_{\mathcal L_h}A_R)_{xy}\) counts neighbors of the **individual target** \(y\) in layer \(h\) about \(x\). Comparing these entries across orbitals in one BFS layer tests distance-regularity; comparing only layer totals does not. I do not know a published winning move in this family.

**3. Quaternary Lee quotients.** Hammons et al. (1994) on the \(\mathbb Z_4\)-linearity of Kerdock, Preparata and related codes is the classical source for the Gray-map construction; Delsarte’s association-scheme approach supplies the completely regular code viewpoint. Neither implies that the proposed cyclic quotients are distance-regular. The binary factor degrees of \(x^n-1\) are \(1,2,4,4,4\) for \(n=15\) and \(1,2,3,3,6,6\) for \(n=21\). Thus the odd-length lift gives just **243 and 729 ideals**, respectively, *before* the index cutoff. An exact pre-BFS filter is that the Gray image is binary linear iff \(2(a*b)\in C\) for every pair of additive generators, with \(*\) coordinatewise multiplication. For a nonlinear survivor, the dual Lee weights give the eigenvalues \(2n-2w_L(z)\); the one-root neighbor counts in the translation quotient still have to certify the graph.
