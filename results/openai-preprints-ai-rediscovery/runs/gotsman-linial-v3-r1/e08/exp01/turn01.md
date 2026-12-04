REPORT:

The proposed matching argument proves the restricted bound on paper. For \(M=32(1+\lceil K^2\rceil)\), every unit vector \(v\) and every \(H,\lambda\) satisfying the stated hypotheses obey
\[
\sup_t I\!\left(\operatorname{sgn}\!\left(\lambda(v^\top x)^2+\tfrac12x^\top Hx-t\right)\right)
\le 10^5 M\sqrt n.
\]
The spike and residual need not be independent. Neither `answer_P` nor `answer_notP` is proved, and I have no new compiled Lean lemma.

**Retaining cross energy.** Write \(\tau=\|H\|_{\rm op}\le K/\sqrt n\). If \(\sqrt n<64M\), the claim follows from \(I\le n\). Otherwise fix a coordinate \(i\), let \(X\) be the remaining signs, and write \(A=H_{-i,-i}\), \(b=H_{-i,i}\), \(w=v_{-i}\). Put
\[
T=A+2\lambda ww^\top,\qquad \ell=b+2\lambda v_iw .
\]
The two endpoint values before taking the sign are
\[
\tfrac12 X^\top T X+\lambda v_i^2-t\ \pm\ \ell^\top X .
\]
Thus a crossing, including one involving a tie, requires the absolute value of the center to be at most \(|\ell^\top X|\). Crucially, \(\|\ell\|\le\tau+2|v_i|\); we will keep this coordinate-specific bound.

Set aside the \(k=\lceil\sqrt n\rceil\) largest \(|w_j|\) for freezing. Every remaining \(|w_j|\) is at most \(n^{-1/4}\). Deleting \(i\) and setting aside these coordinates leaves squared Frobenius energy at least \(2-2(k+1)\tau^2\ge3/2\), since each removed row and column costs at most \(\tau^2\). A fair independent bipartition retains in its left-to-right rectangular matrix an expected quarter of this energy: each ordered off-diagonal entry is retained with probability \(1/4\). Fix a cut retaining at least \(3/8\).

On each side sort by **signed** \(w_j\), form consecutive batches of size \(M\), and set aside the incomplete batch. This costs at most \(2M\tau^2\le1/16\) in rectangular squared energy. Call the resulting matrix \(C\), and let \(P_L,P_R\) project off the complete batch means. Then
\[
\|P_L C P_R\|_F^2
\ge \|C\|_F^2-\frac nM\tau^2
\ge \frac38-\frac1{16}-\frac1{32}\ge\frac14 .
\]
Indeed, the two orthogonal losses are \(\|(I-P_L)C\|_F^2\) and \(\|P_LC(I-P_R)\|_F^2\); each is at most the number of means removed on its side times \(\|C\|_{\rm op}^2\le\tau^2\).

Match uniformly within each batch, independently on the two sides. Let \(D_L,D_R\) have columns \(e_j-e_h\) for the matched pairs, embedded in the undeleted coordinate space. Within a batch, the expected difference Gram matrix \(DD^\top\) has diagonal \(1\) and off-diagonal \(-1/(M-1)\), so it is \(M/(M-1)\) times projection off the mean. Independence in the trace formula gives
\[
\mathbb E\|D_L^\top A D_R\|_F^2
=\left(\frac M{M-1}\right)^2\|P_L C P_R\|_F^2.
\]
Fix a matching with \(\|D_L^\top A D_R\|_F\ge1/2\), **before revealing any signs**.

Let \(D_0=[D_L\ D_R]\). On each side the sum of the batch widths is at most \(2n^{-1/4}\), since the batches are consecutive in sorted order. Each batch contributes at most \(M/2\) times its squared width to \(\|D_0^\top w\|^2\). Summing on both sides yields
\[
\|D_0^\top w\|^2\le\beta:=4M/\sqrt n\le1/16.
\]
Consequently the full cross matrix \(F=D_L^\top T D_R\) has \(S:=\|F\|_F^2\ge1/16\): the spike changes its Frobenius norm by at most \(2\|D_L^\top w\|\|D_R^\top w\|\le\beta\). Also
\[
\|F\|_{\rm op}\le\|D_0^\top T D_0\|_{\rm op}
\le\gamma:=2\tau+2\beta\le10M/\sqrt n,
\]
because \(\|D_0\|_{\rm op}\le\sqrt2\).

**Revealing pair statuses.** Reveal all unmatched signs, whether each pair is opposite, and the common sign of each agreeing pair. The opposite indicators \(\sigma_j\) are independent fair bits. Conditionally, \(X=c+D\xi\), where \(D=D_0\operatorname{diag}(\sigma)\), \(\xi\) consists of independent fair signs, and \(c\) is the pair-averaging orthogonal projection of \(X\), acting identically on unmatched coordinates. The surviving squared cross energy is
\[
W=\sum_{j,h}F_{jh}^2\sigma_j\sigma_h,\qquad \mathbb EW=S/4,
\]
where \(j,h\) index left and right pairs respectively. Resampling one status changes \(W\) by at most the corresponding row or column mass of \(F_{jh}^2\). Each mass is at most \(\gamma^2\), and the masses on each side sum to \(S\). The independent-variable resampling variance inequality therefore gives
\[
\operatorname{Var}W
\le \tfrac12\left(\sum_j(\text{row mass}_j)^2+\sum_h(\text{column mass}_h)^2\right)
\le S\gamma^2=O_K(1/n),
\]
using \(S\le4\|T\|_F^2\le4(\sqrt2+2)^2\).

**Applying the affine wedge estimate.** Absorb constants into \(\theta\) and set
\[
B=\operatorname{offdiag}(D^\top T D),\quad a=D^\top T c,\quad
u=\ell^\top c,\quad g=D^\top\ell,\quad r=\|g\|,\quad V=\|B\|_F^2.
\]
Let \(p\) be the conditional probability of
\[
\left|\tfrac12\xi^\top B\xi+a^\top\xi-\theta\right|\le |u+g^\top\xi|.
\]
Here \(V\ge2W\), \(V\le4\|T\|_F^2\le48\), and \(\|B\|_{\rm op}\le\eta:=2\gamma\), since removing the diagonal costs at most another copy of the operator norm. The needed unconditional moments are
\[
\mathbb E\|a\|^2\le2\mathbb E\|Tc\|^2\le2\|T\|_F^2\le24,\qquad
\mathbb E(u^2+r^2)=\mathbb E(\ell^\top X)^2=\|\ell\|^2 .
\]
The first uses that the covariance of \(c\) is an orthogonal projection; the second follows by first averaging over \(\xi\).

The affine wedge estimate from the research log now applies with the spike **included** in \(B\) and \(a\). Taking expectations in that estimate and applying Cauchy–Schwarz gives
\[
\frac{\mathbb E[Vp]}4
\le \sqrt{120}\,(\|\ell\|+2\eta)+\sqrt{72}\,\|\ell\|+\sqrt{96}\,\eta
\le20\|\ell\|+32\eta .
\]
There is no independence assumption on \(W\) and \(p\): since \(0\le p\le1\), their covariance has magnitude at most \(\sqrt{\operatorname{Var}W}/2\). Hence
\[
\frac S4\,\mathbb Ep
\le \mathbb E[Wp]+\tfrac12\sqrt{\operatorname{Var}W}
\le \tfrac12\mathbb E[Vp]+\tfrac12\sqrt S\,\gamma .
\]
Using \(S\ge1/16\) and \(\eta=2\gamma\), the crossing probability in direction \(i\) is at most
\[
\mathbb Ep\le32\mathbb E[Vp]+8\gamma
\le2560(\tau+2|v_i|)+8200\gamma .
\]
Finally \(\sum_i|v_i|\le\sqrt n\), \(n\tau\le K\sqrt n\), and \(n\gamma\le10M\sqrt n\). Summing proves the claimed bound uniformly in \(t\).

This closes the proposed arbitrary-direction single-spike estimate. The obstruction to extending it even to unrestricted quadratics is the batch-mean projection step: without the residual operator-norm hypothesis, its loss bound \(n\tau^2/M\) need not leave any cross energy for fixed \(M\).
