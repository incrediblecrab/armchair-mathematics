REPORT: The finite-section certificate fails even for the bilateral shift \(Ue_k=e_{k+1}\) on \(\ell^2(\mathbb Z)\). For every fixed entry \(A_{ij}=1\) and Hilbert–Schmidt bound \(C\ge1\), the optimal residual has the **exact positive limit**
\[
\lim_{n\to\infty}\inf_{\substack{m,\ A=P_mAP_m\\A_{ij}=1,\ \|A\|_{\rm HS}\le C}}
\|P_n(UA-AU)P_n\|_{\rm HS}
=\sqrt{C^2+1}-\sqrt{C^2-1}.
\]
This holds for any enumeration of the coordinate basis. For \(C<1\) the constraints are infeasible.

For the lower bound, write \(a_k=A_{i+k,j+k}\). The commutator entry at \((i+k+1,j+k)\) is \(a_k-a_{k+1}\). Take near-minimizers along a subsequence realizing the liminf and extract a further subsequence on which every \(a_k\) converges, say to \(b_k\). Then \(b_0=1\) and \(s=\sum_k|b_k|^2\le C^2\), by passing to the limit in finite sums. Every finite set of the indicated commutator entries is eventually inside the compression, so the liminf is at least \(\bigl(\sum_k|b_k-b_{k+1}|^2\bigr)^{1/2}\).

Orient each edge of \(\mathbb Z\) away from zero. The vector of values of \(b\) at the inner endpoints has squared norm \(s+1\): zero occurs twice and every other vertex once. The outer endpoints have squared norm \(s-1\): zero is omitted. The reverse triangle inequality therefore bounds the difference norm below by \(\sqrt{s+1}-\sqrt{s-1}\), which decreases with \(s\). This gives the claimed lower bound.

For sharpness, use only the indicated matrix diagonal, with \(b_0=1\) and \(b_k=q^{|k|}\) for \(k\ne0\), where \(q=\sqrt{(C^2-1)/(C^2+1)}\). Its squared norm is \((1+q^2)/(1-q^2)=C^2\). The outer endpoint vector is \(q\) times the inner one, so equality holds. Truncating this diagonal preserves the fixed entry, never increases its norm, and gives finite matrices whose commutators converge in Hilbert–Schmidt norm. This proves the matching upper bound.

The obstruction is not an artifact of the Hilbert–Schmidt bound: if a compact \(K\) commutes with \(U\), then for every \(j\), \(\|Ke_j\|=\|Ke_{j+k}\|\to0\) as \(k\to\infty\), since \(e_{j+k}\) tends weakly to zero. Thus \(K=0\). Yet the closed span of \(\{e_k:k\ge0\}\) is nontrivial and invariant. The line is therefore dead **as a universal certificate**: failure can coexist with an invariant subspace. Neither `answer_P` nor `answer_notP` is proved.
