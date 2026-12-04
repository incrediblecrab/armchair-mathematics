REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an **exact tail-LP optimum** on a nonmonotone multiscale family with doubling bound 16. The tail test passes, but the retained-mode cancellation estimate fails at **every translate**. I also obtained a general obstruction: at fixed doubling bound, if cancellation is to follow from dimension and the upper Lipschitz bound alone, retaining even \(J^{(1/2-\varepsilon)J}\) frequencies is insufficient for all sufficiently large \(J\).

**Exact test family.** Take \(G=\mathbb Z/4^m\) and the Hilbert orbit
\[
\Phi(x)=\bigl(2^{-i}\exp(2\pi i x/4^{i+1})\bigr)_{0\le i<m}
\in\mathbb C^m=\mathbb R^{2m}.
\]
Write \(d(h)=\|\Phi(h)-\Phi(0)\|\). For \(h\ne0\), let \(k\) be the largest integer with \(4^k\mid h\), and put \(u(h)=2^{-k}\). Levels below \(k\) contribute zero, level \(k\) contributes either \(2\cdot4^{-k}\) or \(4\cdot4^{-k}\) to \(d(h)^2\), and the later levels contribute at most \(4\sum_{i>k}4^{-i}\). Thus
\[
\sqrt2\,u(h)\le d(h)\le (4/\sqrt3)\,u(h).
\]
In particular \(d(4^k)<d(2\cdot4^k)>d(3\cdot4^k)\): even the entire later contribution is less than the gap \(2\cdot4^{-k}\). The prefix ultrametric \(u\) is 4-doubling, since fixing one more base-four digit halves the scale. Covering a \(u\)-ball of radius \(r/\sqrt2\) twice gives 16 balls of radius \(r/(4\sqrt2)\), each contained in a \(d\)-ball of radius \(r/\sqrt6<r/2\). This proves the claimed uniform doubling bound with the open-ball convention.

Let \(E_T(h)\) denote the LP minimum in the question. Set \(q=4^{m-1}\), \(A=4^{-(m-1)}\), and retain the band \(T_k=\{\chi:4^k<\operatorname{ord}(\chi)\le q\}\). For \(k<m-1\), put \(p=q/\gcd(h,q)\). Then
\[
\boxed{E_{T_k}(h)=A\bigl(2+2\cos(\pi/(2p))\bigr).}
\]
Here is a matching primal and dual certificate. Write \(W=2+2\cos(\pi/(2p))\) and index characters by \(a\bmod 4q\). Among odd \(a\), the maximum of \(L_h(a)\) is \(W\): their phases at \(h\) run over the odd powers of a primitive \(4p\)-th root. Also \(L_q(a)=2\) for odd \(a\), whereas \(L_q(a)=4\) for \(a=2\bmod4\). All remaining discarded characters have order at most \(4^k\) and kill \(h\). Hence the single primal weight \(w_q=W/2\) suffices and costs \(AW\), since \(d(q)^2=2A\).

Conversely, choose an odd \(a\) attaining \(W\). For \(q\mid s\), \(A L_s(a)=d(s)^2\), since only the last orbit coordinate contributes and odd powers preserve the chord lengths of fourth roots. For \(q\nmid s\), \(d(s)^2\ge 2\cdot4^{-(m-2)}=8A\ge A L_s(a)\). Thus dual mass \(A\) on this one discarded character certifies the matching lower bound. At the remaining level \(k=m-1\), \(T_k\) is empty and the optimum is \(d(h)^2\), witnessed by the original orbit spectrum and the primal weight \(w_h=1\).

Consequently \(E_{T_k}(h)/d(h)^2\le 2\cdot4^{-(m-1-k)}\). This passes the proposed strict tail test for arbitrarily large \(J\) by increasing the scale gap. **It is cancellation, not the tail or doubling bound, that fails.** Let \(v_0,\dots,v_3\) be centered regular tetrahedron vertices of side one, and let \(b_i(x)\) be digit \(i\) of \(x\) in base four. Use the six-dimensional chart
\[
f(x)=\frac1{\sqrt2}\left(\sum_{i\ {\rm even}}2^{-i}v_{b_i(x)},
                           \sum_{i\ {\rm odd}}2^{-i}v_{b_i(x)}\right).
\]
For lag \(h\), the first differing digit is \(k\) at every translate. The total increment is at most \(2u(h)/\sqrt2\le d(h)\). In the parity block containing \(k\), the leading increment before normalization has length \(u(h)\); later increments in that block total at most \(u(h)/3\). Therefore the normalized increment is at least \(2u(h)/(3\sqrt2)\ge d(h)/\sqrt{24}\).

The **same lower bound holds after projection onto \(T_k\)** when \(k<m-1\). Indeed, digit term \(i\) is periodic modulo \(4^{i+1}\) and has mean zero on every residue class modulo \(4^i\). Its Fourier support lies entirely in \(4^i<\operatorname{ord}(\chi)\le4^{i+1}\). Projection therefore keeps exactly the terms \(k,\dots,m-2\), preserving the leading digit and the geometric tail estimate. For \(J\ge6\), padding this chart with zeros gives no translate with retained increment at most \(d(h)/(2J)\).

**General frequency-count obstruction.** Let \(G\) be any finite cyclic Hilbert orbit of size \(N\) and doubling bound \(b\), taking the quotient by the stabilizer. Fix a frequency budget \(M\). Call a nonzero lag *eligible* if some \(|T|\le M\) has \(E_T(h)<d(h)^2/(4J^2)\). This includes every lag passing the proposed test for any fraction \(0<\tau\le1\). If there are eligible lags, let \(r\) be their smallest distance and take a witnessing \(h,T\) there.

Write \(R=r/2\), \(V=|B(0,R)|\). Consider the Hilbert-valued chart
\[
F(x)_z=(R-d(x,z))_+/\sqrt{2V},\qquad z\in G.
\]
It is 1-Lipschitz: at most \(2V\) coordinates change, each by at most \(d(x,y)/\sqrt{2V}\). At lag \(h\) the two supports are disjoint, so
\[
\|\Delta_h F(x)\|^2\ge \frac{R^2|B(0,R/2)|}{4V}\ge\frac{r^2}{16b}.
\]
The last inequality uses translation invariance and doubling. For each coordinate \(z\), the function \(x\mapsto\Delta_h F(x)_z\) is supported on at most \(2V\) translates. By Cauchy–Schwarz with normalized counting measure, any single squared Fourier coefficient is at most \(2V/N\) times that function's mean square. Thus \(T\) captures at most a fraction \(2MV/N\) of the increment energy. Parseval and the LP constraints bound the discarded mean square above by \(E_T(h)\) for every 1-Lipschitz Hilbert-valued chart, including \(F\). Hence
\[
E_T(h)\ge (1-2MV/N)_+\,r^2/(16b).
\]
For \(J^2\ge8b\), eligibility forces \(N<4MV\).

Now take a maximal \(\eta\)-separated net with \(\eta=r/(8J)\). Its open \(\eta/2\)-balls are disjoint. Iterating \(|B(0,2t)|\le b|B(0,t)|\) shows that the net size \(n\) satisfies
\[
n\le N/|B(0,\eta/2)|<4M b^{\lceil\log_2(8J)\rceil}.
\]
This gives a single chart protecting **all** eligible lags, not just the minimizing lag, when \(M\le J^{(1/2-\varepsilon)J}\), \(b,\varepsilon>0\) fixed, and \(J\) sufficiently large. To see this, project the net's Hilbert span to \(\mathbb R^J\) by a Gaussian matrix of entry variance \(1/J\). Put \(B=2\sqrt{\log J}\). For each unit secant, the probability that its projected length falls outside \([2B/J,B]\) is at most
\[
(2\sqrt e\,B/J)^J+(\sqrt2/J)^J.
\]
Indeed, \(J\) times the squared length is \(\chi_J^2\); exponential Markov bounds with parameters \(-1/(2(2B/J)^2)\) and \(1/4\) give the two terms. Multiplying by \(n^2\) still gives a quantity tending to zero: its logarithm is at most \(-2\varepsilon J\log J+O(J\log\log J)+O_b(\log J)\).

Choose a successful projection and divide by \(B\). On the net it is 1-Lipschitz with lower factor \(2/J\). Kirszbraun's theorem extends it 1-Lipschitzly to the orbit, since both spaces are Hilbert. Using net points within \(\eta\) of both endpoints gives, whenever \(d(x,y)\ge r\),
\[
\|f(x)-f(y)\|\ge 2d(x,y)/J-(2+4/J)\eta>d(x,y)/J.
\]
At every eligible lag, a translate with retained increment at most \(d(h)/(2J)\) must therefore have discarded increment greater than \(d(h)/(2J)\). Such translates cannot occupy fraction \(\tau\) if \(E_T(h)<\tau d(h)^2/(4J^2)\).

This rules out forcing the two estimates from dimension and 1-Lipschitzness alone with the stated frequency budget, even if the lag and retained set depend on the chart. It does **not** rule out using lower-Lipschitz constraints at ineligible lags, or retaining larger frequency sets. The general cyclic case, and hence the formal question, remains unresolved here.
