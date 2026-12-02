**Neither \(\mathrm{Sp}_6(2)\) action is a counterexample.** The exact derangement proportions are \(3355/10368\) on the 36 plus-type forms and \(4321/13440\) on the 28 minus-type forms. Both exceed \(89/325\). I do not have a certified counterexample from the other proposed actions.

**Quadratic forms: an exact rank-three check.** Use the classical model of \(V\) as even subsets of an 8-set modulo complementation, with \(Q(A)=|A|/2\bmod 2\). Its stabilizer is \(O_6^+(2)\cong S_8\). Under this stabilizer the plus forms are \(Q\) itself and the 35 unordered partitions into two 4-sets; the minus forms are the 28 pairs. Thus both calculations use just the cycle types of \(S_8\).

For a cycle type \(\lambda=(1^{m_1}2^{m_2}\cdots)\), put \(z_\lambda=\prod_j j^{m_j}m_j!\). Its fixed minus-form count is \(p_\lambda=\binom{m_1}{2}+m_2\). Its fixed plus-form count is
\[
f_\lambda=1+\tfrac12\left([x^4]\prod_j(1+x^j)^{m_j}
+\mathbf1_{\text{all cycles even}}\,2^{\sum_jm_j}\right).
\]
The two terms count 4-sets carried to themselves and to their complements, respectively. Weighting each element of the plus stabilizer by \(1/f_\lambda\) corrects for the number of plus stabilizers containing it. This gives
\[
\delta_+=1-\sum_{\lambda\vdash8}\frac1{z_\lambda f_\lambda}
=\frac{3355}{10368},\qquad
\delta_-=\sum_{\substack{\lambda\vdash8\\p_\lambda=0}}\frac1{z_\lambda f_\lambda}
=\frac{4321}{13440}.
\]
The second sum misses no minus derangements: every symplectic \(g\) fixes some refinement, since the linear functional \(Q(gv)-Q(v)\) vanishes on \(\ker(g-1)\) and hence factors through \(g-1\). This gives a shortcut for \(m=4,5\) too: use classes of **one** orthogonal stabilizer \(O^+_{2m}(2)\). For its representative \(h\), \(f\) and \(p\) are respectively the numbers of zeros and ones of \(Q\) on \(\ker(h-1)\), including the zero vector in \(f\).

**Tits group: use class fusion rather than permutation generators.** The classical source is Conway et al., *Atlas of Finite Groups* (1985); the technique is Frobenius’s coset permutation character. For either proposed \(H\), an exact certificate needs only the **image** of the subgroup class fusion \(\phi\):
\[
\delta(G/H)=\sum_{C\notin\operatorname{im}\phi}\frac1{|C_G(c)|},\qquad c\in C.
\]
Use the table of \(G={}^2F_4(2)'\), not the full \({}^2F_4(2)\). A stored fusion for the actual embedding suffices; if a character-table calculation gives several candidate fusions, check whether they give the same missing-class sum before choosing one.

**Lyons and Thompson: the ordinary ATLAS tables suffice.** No subgroup fusion or permutation representation is needed. After checking that exactly one class has order 2, retain **one entry per class** with odd centralizer order, including repeated orders. The reason is exact: \(g\) fixes an involution under conjugation if and only if \(C_G(g)\) contains an involution. In GAP the proportion is therefore `Sum(Filtered(SizesCentralizers(t), c -> c mod 2 = 1), c -> 1/c)`. I do not recall the odd-centralizer lists reliably enough to report either ratio; these two actions, the two Tits actions, and ranks four and five remain undecided here.
