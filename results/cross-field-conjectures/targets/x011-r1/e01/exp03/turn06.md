REPORT:

**No counterexample was found. The exact computation rules out simultaneous advantage for every allowed strategy at \(n=4\), and the same result follows for \(n=5\).** For \(n\ge6\), the tested families produced no strict hit, but the general question remains open.

The four-axis result applies beyond swap mixtures. Let \(T_i\) be the Bloch linear part of receiver \(i\)’s marginal channel. For orthogonal input directions \(a,b\), the normalized Choi state gives
\[
\|T_1a\|^2+\|T_2b\|^2\le1:
\]
the two corresponding Pauli correlations are expectations of anticommuting observables squaring to \(I\). Choose \(a\) as a top input singular direction of the marginal with larger top singular value, and \(b\perp a\) in the other marginal’s top-two input plane. The latter receiver’s two largest squared singular values therefore sum to at most one. Its effective decoder vectors all lie, up to rotation, in an ellipsoid with semiaxes \((\sqrt q,\sqrt{1-q},\sqrt{1-q})\) for some \(q\in[1/2,1]\).

For **every four vectors** \(v_1,\ldots,v_4\) in that ellipsoid, the computation certified
\[
\frac18\sum_{s\in\{\pm1\}^4:\,s_1=1}\left\|\sum_{j=1}^4s_jv_j\right\|\le\frac32.
\]
On \(q\in[1/2,511/512]\), a circumscribed polar polygon reduced the check to 1,001 unordered vertex quadruples, with arbitrary azimuths; rational tangent bounds certified all eight parameter intervals. On \([511/512,1]\), all 163,185 polar boxes were certified: 5,845 by the small-cap inequality, 2,910 by the slope bound, and 154,430 by classical slack. None remained unresolved. By Eq. (61), optimizing every preparation along its signed vector sum thus gives the weaker receiver at most \(1/2+(3/2)/8=11/16\). Measurement biases and channel translations cancel under the uniform signs.

Crucially, **the weaker receiver is selected by the channel alone**. For any \(n\ge4\), its score is the average of its four-coordinate restriction scores, with the other input bits averaged out. Hence \(\min(S_1,S_2)\le11/16\) for every \(n\ge4\). This is tight at \(n=4,5\): encoding the majority bit in the computational basis and applying \(V|j\rangle=|jj\rangle\) gives both receivers exactly \(11/16\). It does not settle \(n=6\), where \(S_C=21/32\).

Across the 361,430 flagless swap-mixture parameter tests, including block sizes totaling up to \(n=34\), the second-moment bound rejected 207,976 and exact radical bounds rejected the remaining 153,454. Independently tilted readouts and optimized preparations therefore look unpromising in the larger cases tested; those finite exclusions are not a proof for \(n\ge6\).
