REPORT:

**The hypothesis is false: no affine \(\widetilde A_2\) counterexample exists.** Two exact, unbounded Presburger computations found that whenever \(q_w(x)=0\) and some \(x\le z\le w\) has \(q_w(z)>0\), there is an upward reflection neighbor \(y\le w\) with \(q_w(y)>0\) retaining every descent in \(D=D_R(x)\cap D_R(w)\). This proves the §1.2 assertion in this type: any admissible \(J\) is contained in \(D\). It does not settle other types.

The computation split tops \(w\) by their six residue permutations, six coordinate orderings, and whether each of the two successive sorted gaps was the smallest positive gap allowed by its residues or at least three larger. These **144 disjoint cases** were checked to exhaust all tops, with no length bound. Allowing all six residue permutations independently for \(x\) and \(z\) gave **5,184 branches; every counterexample set was empty**. The witness \(z\) was not required to retain \(D\).

For the degree calculation, the prefix-rank criterion gave \(u\le w\) exactly when \(L_i\le u_i\le U_i\) for each coordinate of a valid window, where
\[
L_i=\min_j(w_j+3[j<i]),\qquad U_i=\max_j(w_j-3[j>i]).
\]
For each \(a<b\), the full degree counts all integers \(k\) for which \(u_b+3k\in[L_a,U_a]\) and \(u_a-3k\in[L_b,U_b]\). One computation summed these interval counts. The second independently tested whether the three intervals could supply \(\ell(w)+1\) reflections, checked all **864** chart/residue box predicates against prefix rank, and tested upward orientation directly by Bruhat order. Descent retention included the affine descent \(u_3>u_1+3\).

An independent subword enumeration through \(\ell(w)=26\) illustrates why eligibility matters: of **9,504** zero-defect pairs with positivity above, **3,606** lost at least one positive upward neighbor after the descent filter, and **780** had exactly one eligible positive neighbor. None lost them all.
