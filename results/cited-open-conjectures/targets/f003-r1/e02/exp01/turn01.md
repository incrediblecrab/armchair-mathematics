REPORT:

**The projection hypothesis holds.** Projection along an elementary abelian normal subgroup preserves both nonvanishing and augmentation of integral idempotents. Consequently, a smallest finite latin counterexample must have an inner group with **no nontrivial solvable normal subgroup**. This gives an exclusion criterion, not a counterexample to the finite latin conjecture.

Let \(N\cong(C_p)^d\), \(A=\mathbb F_p[N]\), \(I=\ker(\varepsilon_A)\), and \(M=\mathbb F_p[X]\). Orbit projection sums the coefficients on each orbit. Its kernel is spanned by the differences \(e_{na}-e_a=([n]-1)\cdot e_a\), so it is exactly \(IM\), without any freeness assumption on \(N\).

Write \(C_b(n)=S_bnS_b^{-1}\). Since \(S_{mb}=mS_bm^{-1}\), we have
\[
(na)*(mb)=\bigl(C_b(n)+(1-C_b)(m)\bigr)\cdot(a*b).
\]
In particular, the output orbit depends only on the two input orbits. More precisely, for \(P,Q\in A\), bilinear extension gives the exact product
\[
(P\cdot e_a)(Q\cdot e_b)
=\bigl((C_b)_*(P)\,(1-C_b)_*(Q)\bigr)\cdot e_{a*b},
\]
where the stars denote the group-algebra maps induced by the two endomorphisms of \(N\). Both preserve augmentation, hence preserve every power of \(I\). Thus \((I^rM)(I^sM)\subseteq I^{r+s}M\), even when the stabilizers of \(a\) and \(b\) differ.

Now \(A\cong\mathbb F_p[t_1,\ldots,t_d]/(t_1^p,\ldots,t_d^p)\), with \(I=(t_1,\ldots,t_d)\). An idempotent in \(IM\) belongs by repeated squaring to \(I^{2^k}M\), which is zero once \(2^k>d(p-1)\). If an integral idempotent \(u\) projects to zero, its reduction modulo \(p\) therefore vanishes. From \(u\in p\mathbb Z[X]\) and \(u=u^2\) follows \(u\in p^{2^k}\mathbb Z[X]\) for every \(k\), so \(u=0\). Projection preserves augmentation because it sums, rather than discards, fiber coefficients.

**Exact computation with distinct stabilizers.** Take \(B=\mathbb F_5^2\) and \(X=\mathbb Z_3\times B\) with
\[
(i,x)*(j,y)=(2j-i,-x+\mu(i-j)y),\qquad \mu(0)=2,\quad \mu(\pm1)=-1.
\]
This is the fiber product of two order-15 tables with \(c=0\) from the research log. Its rows are bijective. The translations \(x\mapsto x+h_i\) with \(h_0+h_1+h_2=0\) form \(N\cong(C_5)^4\): the permutations \(S_{(j,y)}S_{(j,0)}^{-1}\) supply the cyclic shifts of \((2y,-y,-y)\), which span \(N\), and conjugation by \(S_{(j,y)}\) sends \(h_i\) to \(-h_{2j-i}\). The three orbit stabilizers are the distinct subgroups \(h_i=0\).

Starting at the orbit kernel and replacing each space by the span of all its ordered products, the **exact dimensions** over \(\mathbb F_5\) are
\[
72\ \longrightarrow\ 66\ \longrightarrow\ 45\ \longrightarrow\ 3\ \longrightarrow\ 0.
\]
Indeed, each fiber has group algebra \(\mathbb F_5[s,t]/(s^5,t^5)\) with augmentation ideal \(J=(s,t)\). Within one fiber the two input substitutions are induced by \(-1\) and \(2\) on \(B\), both automorphisms, so products from \(J^r,J^r\) span **all** of \(J^{2r}\). Counting monomials of degree at least \(1,2,4,8,16\) gives \(24,22,15,1,0\) per fiber. The quotient is \(R_3\), whose translation subgroup descends to a singleton, so this order-75 table is excluded at every integral coefficient height.

Finally, \(X/N\) is latin: its columns are permutations because \(S_b\) permutes \(N\)-orbits, and each row is surjective because \(a*b=z\) can be solved upstairs for any target representative \(z\). Finiteness makes those rows bijective. A nontrivial \(N\leq\operatorname{Inn}(X)\) moves a point, so the quotient is strictly smaller. Any nontrivial solvable normal subgroup supplies such an \(N\): in its last nonzero derived subgroup, take the elements killed by a prime dividing its order. This subgroup is nontrivial, elementary abelian, and characteristic there, hence normal in \(\operatorname{Inn}(X)\). An augmentation-zero counterexample would therefore descend to a smaller one.
