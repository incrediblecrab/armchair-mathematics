REPORT: The \(n=25\) rotated Lehmer-digit weight construction fails for **all 12 choices of the nonsquare \(\nu\)**, even with independent weight tables for the two normalized tails. No translation search is needed: every table fails a necessary slope count. This rules out the proposed construction, not unrestricted tiling of \(S_{25}\).

The exact obstruction occurs at the odd permutation \(g=(0\,1)\). Write \(F=\mathbb F_5[z]/(z^2-2)\), with \(a+bz\) labeled \(a+5b\), and \(P=(F^\times)^4\). For \(tg=r_Ca_t\), the offset \(a_t^{-1}b_C\) is the unique \(q\in Q\) for which \(t(gq)\) is selected. Thus the 300 offsets must exhaust \(Q\). Exactly **150** must have slope outside \(P\): six of the twelve square slopes lie outside \(P\), each with 25 translations. The computed count at \(g\) is instead **24 or 276**.

The certificate can be rebuilt as follows:

1. Project each weight slope to its bit in \((F^\times)^2/P\). For each tail type, absorb the zero-digit weights into one constant bit. On the rotated prefix \(p_0,\ldots,p_{22}\), use \(d_i=\#\{j>i:p_j<p_i\}\). The constant and the indicators \([d_i=d]\) for \(1\le i\le21,\ 1\le d\le22-i\) give 232 columns per tail, 464 total.
2. Use the 600 odd rows \(g=t_0p\), with \(t_0\) ranging over all transpositions and \(p\) having image list either \([0,1,\ldots,24]\) or \([2,3,\ldots,24,0,1]\). For each \(tg\) with last images \(u,v\), set \(h=1\) if \(v-u\) is square and \(h=\nu\) otherwise. Then \(s=(v-u)/h\) is the slope of \(a_t\); normalize each image \(y\) to \((y-u)/s\) before rotating the prefix. XOR the 300 feature vectors to form the matrix row. Its required dot product is \(\bigoplus_t[s\notin P]\), since 150 is even. Every computed right-hand side was zero.
3. For **each** \(\nu\), binary elimination gave rank **300** after the first block and **460** after both. The four kernel generators are the constant column and the mask of all odd digit values, separately for each tail type. Evaluating all 16 kernel vectors at \(g=(0\,1)\), eight gave 24 offset slopes outside \(P\), and eight gave 276. None gave 150.

Hence no choice of the ordered affine weights can produce a counterexample within this hypothesis.
