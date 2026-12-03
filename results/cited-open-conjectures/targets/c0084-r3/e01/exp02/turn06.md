REPORT:

**No counterexample exists in the proposed family, for either mark, in any rank.** Whenever \(q_w(x)=0\) but some element of \([x,w]\) has positive defect, a specific reflection works: swap the mark of \(x\) with the next larger letter present in its signed window, in the order \(1<\cdots<n<-n<\cdots<-1\). This preserves the decreasing tail and raises the length by one. The result is specific to the three-negative tops tested here; it does not settle the general parabolic assertion.

The exact enumeration for \(3\le n\le14\) counted all \(n^2\) reflections, including flag stabilizers. It checked for positive defect **anywhere above \(x\)**, not just at reflection images. Checking maximal representatives suffices because the degree is constant on each right coset below the maximal top (Lemma 6.1).

| Top mark | Tops | Pairs \(x\le w\) in \(M_J\) | Pairs with \(q_w(x)=0\) and positive defect above | Of those, successor below \(w\) with defect \(1\) |
|---|---:|---:|---:|---:|
| \(-b\) | 1,365 | 2,050,893 | 1,353 | 1,353 |
| \(-c\) | 1,365 | 1,915,589 | 4,356 | 4,356 |

**Why rank 14 suffices.** For a flag \(F\le U\), retain the core \(C=N_U\cup N_F\cup\{|p_F|\}\), of size at most seven. For any set of indices \(S\supseteq C\), let \(Q_S(F)\) be the defect after deleting indices outside \(S\) and relabeling in order. Write the defect as \(d_w(F)-d_w(w)\), using \(d_w(w)=\ell(w)\). Each reflection involves at most two indices, and its two interval-membership tests are unchanged by deleting unused positive indices outside its support. Consequently
\[
Q_S(F)=Q_C(F)+\sum_{i\in S\setminus C}\delta_i+
\sum_{\{i,j\}\subseteq S\setminus C}\epsilon_{ij}.
\]
Here \(\delta_i=Q_{C\cup\{i\}}(F)-Q_C(F)\). The full-window Bruhat subword computation exhausted all 4,931 one-index insertion patterns: the counts for \(\delta_i=0,1,2,3,4\) were respectively \(3719,782,362,63,5\), with no negative values. Also \(\epsilon_{ij}\in\{0,1\}\): the ordinary swap of two unused positive letters fixes both flags, while the signed swap creates five negatives at the top and hence is not below it. Thus defect cannot decrease on reinsertion, and any positive defect can be retained using the core and at most two additional indices.

Now suppose \(X\) has zero defect and \(Z\ge X\) has positive defect below \(U\), taking \(Z\) maximal in its coset. Retain the three top indices, the negatives and marks of \(X\) and \(Z\) (at most eight more indices), the at most two indices needed to retain positive defect at \(Z\), and the successor letter of \(X\) if it exists. That is at most **14 indices**. Compression preserves flag order, keeps \(Q(X)=0\), and keeps \(Q(Z)>0\). The finite check therefore supplies the successor witness. Since the original successor was retained, it is the same letter after reinsertion, and its defect stays positive.

For the \(B_6\) regression, the full-window check gave \(w=(-4,-3,-5,6,2,1)\), \(\ell(w)=23\), and \(x=(3,-5,-6,4,2,1)\) of degree \(23\). Flipping \(4\) gives degree \(24\) but disorders the tail. Swapping the mark \(3\) with its successor \(4\) gives \((4,-5,-6,3,2,1)\), also of degree \(24\): the required visible neighbor has defect \(1\).
