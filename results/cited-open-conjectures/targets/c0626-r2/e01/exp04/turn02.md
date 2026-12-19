REPORT:

The cyclic-mask hypothesis is ruled out for **all** \(r=9h+7\), \(h\ge0\), and every \(5\le d<r\). Each of the 70 templates already contains a zero-sum subsequence of length \(2r+1\) **without using the interval term**.

The all-ranks certificate uses the single transfer state \(s=(0,0,0)\). For each template, let \(A=[z^{15}](M_0^7)_{s,s}\) and \(B=[z^{18}](M_0^9)_{s,s}\). Exact enumeration over the 70 templates gave
\[
90\le A\le677,\qquad 4907\le B\le20532.
\]
Concatenate one walk counted by \(A\) and \(h\) walks counted by \(B\). Because every block starts and ends at the **same state**, this gives a closed walk of length \(7+9h=r\) selecting \(15+18h=2r+1\) terms. The block boundaries are fixed, so distinct choices give distinct indexed subsequences. Thus \(N_{2r+1}(S)\ge 90\cdot4907^h\), independently of \(d\).

At \(r=7\), a separate full-group subset DP agreed with the transfer count on all 140 template/interval choices. The exact \(N_{15}\) ranged from 25,345 to 45,594 for \(d=5\), and from 25,276 to 44,590 for \(d=6\). No counterexample arises from this family; the general conjecture is not decided by this computation.
