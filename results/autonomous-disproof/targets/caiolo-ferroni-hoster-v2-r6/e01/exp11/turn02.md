REPORT:

**No integer shift gives a counterexample in this family, for any six widths \(n_i\ge2\).** An exact sign certificate shows that every resulting dual Chow polynomial has five distinct negative real zeros. This rules out the sliding-pencil hypothesis, not a counterexample to Conjecture 7.3 elsewhere.

Let \(e_j\) be the \(j\)-th elementary symmetric polynomial in the six widths, and \(R\) the sixfold intersection count. Writing \(H^*(x)=(1+x)^5\Gamma(x/(1+x)^2)\), the exact flag computation gives \(\Gamma(u)=A+Bu+Cu^2\), where
\[
\begin{aligned}
A&=e_5-5-R,\\
B&=26e_5+2e_3+3e_2+4e_1-89-52R,\\
C&=43e_5+8e_3+3e_2+16e_1+14-136R.
\end{aligned}
\]
To obtain these coefficients, count flags in increasing codimension. Below an affine flat, lower flags are nested subsets of its pencil support. At rank five, each five-set \(I\) contributes \(\prod_{i\in I}n_i-R\) ordinary points, and the \(R\) sixfold points have six-element support. A flag that enters infinity continues through nested supersets of the preceding support, with each infinity flat ranked by support size plus one. Inclusion–exclusion on rank sets gives the flag \(h\)-vector; summing its stable-complement entries as in Theorem 4.9 gives \(A,B,C\).

**Certificate for all shifts.** Put \(s_j=e_j(n_1-2,\ldots,n_6-2)\). Substitution gives
\[
4\Gamma(-1/2)
=-232-262s_1-131s_2-56s_3-20s_4-5s_5-36R<0.
\]
Also \(6R\le e_5\): a choice of levels in any five pencils extends to at most one sixfold point. This bound and \(e_5\ge192\) give \(A>0\) and \(C>0\). Hence \(\Gamma\) has one root below \(-1/2\) and one in \((-1/2,0)\). Each negative root \(u\) gives two distinct negative solutions of \(x/(1+x)^2=u\); the fifth zero is \(-1\). Thus no negative-discriminant interval intersects even the bound \(0\le R\le e_5/6\).

The finite sweep covered **18,564** nondecreasing width tuples \(2\le n_i\le14\) and **816,816** shift cases, including one disjoint shift per tuple. The smallest observed \(B^2-4AC\) was **14,645,985**, at \(n=(2,2,2,2,2,2)\), \(b=6\), \(R=20\), with \((A,B,C)=(167,4411,7202)\). For these widths the exact overlap counts at \(b=3,\ldots,9\) were \(1,6,15,20,15,6,1\), and zero at every other shift.
