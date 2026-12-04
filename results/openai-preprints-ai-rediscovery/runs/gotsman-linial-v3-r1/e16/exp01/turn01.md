REPORT:
**The permutation-invariant PSD covariance search cannot produce a divergent family.** For every centered Gaussian multilinear polynomial of degree at most \(d\) with permutation-invariant covariance and \(v_s>0\), I obtain the uniform bound
\[
\mathbb E I(\operatorname{sgn}p)\le d\sqrt n+2\sqrt{nd}+8d+8.
\]
This covers arbitrary layer variance profiles, including as \(n/d^2\to\infty\). It is a paper bound for the proposed search, not a Lean proof of `answer_P` or `answer_notP`.

**Layer decomposition.** Identify a vertex with its set \(S\) of positive coordinates. Factor the covariance so that \(p(S)=\langle G,F(S)\rangle\), where \(G\) is standard Gaussian and \(F\) is a vector-valued polynomial of degree at most \(d\) in the membership indicators. Assume \(d\le n/4\); otherwise \(I\le n<4d\) suffices. Call a layer central if \(n/4\le s\le 3n/4\).

For an array \(h\) on \(j\)-sets write \(L_{s,j}h(S)=\sum_{A\subseteq S,\ |A|=j}h(A)\). Use counting inner products, let \(U\) lift arrays by one layer by summing over immediate subsets, and let \(D=U^*\). Call \(h\) harmonic if \(Dh=0\), with all level-zero arrays harmonic. On each central layer,
\[
F(S)=\sum_{j=0}^d L_{s,j}H_j(s)(S),
\]
where \(H_j(t)\) is a harmonic-array-valued polynomial in \(t\) of degree at most \(d-j\). Indeed, write the degree-\(k\) membership coefficients as an array \(c_k\). Iterating \(\operatorname{im}U\oplus\ker D\) gives \(c_k=\sum_{j\le k}L_{k,j}h_{kj}\) with harmonic \(h_{kj}\), since \(L_{k,j}=U^{k-j}/(k-j)!\). Counting intermediate \(k\)-sets then gives
\[
H_j(t)=\sum_{k=j}^d \binom{t-j}{k-j}h_{kj}.
\]

Under the uniform measure on layer \(s\), different harmonic levels are orthogonal, and lifting level \(j\) multiplies its counting squared norm by
\[
w_j(s)=\frac{\binom{n-2j}{s-j}}{\binom ns}
      =\frac{(s)_{\underline j}(n-s)_{\underline j}}{(n)_{\underline{2j}}},
\]
where the underlines denote falling factorials. To check this, on level \(k\) direct counting gives \(DU-UD=(n-2k)I\): the off-diagonal terms cancel. Thus for harmonic \(h\) on level \(j\),
\(DU^rh=r(n-2j-r+1)U^{r-1}h\) by induction. Repeated adjunction gives \(\|L_{s,j}h\|^2=\binom{n-2j}{s-j}\|h\|^2\) before dividing by \(\binom ns\). For \(j<k\), moving \(D^{s-k}\) onto \(U^{s-j}h\) leaves a multiple of \(U^{k-j}h\), orthogonal to \(\ker D\) on level \(k\).

Put \(R_s=(\sqrt{w_j(s)}H_j(s))_{j=0}^d\), so \(v_s=\|R_s\|^2\). For a uniform immediate extension \(T\supset S\),
\[
\mathbb E[L_{s+1,j}h(T)\mid S]
=\left(1-\frac j{n-s}\right)L_{s,j}h(S).
\]
Indeed, for each \((j-1)\)-subset \(A\subseteq S\), harmonicity replaces the sum of \(h(A+i)\) over \(i\notin S\) by minus its sum over \(i\in S\setminus A\); each \(j\)-subset of \(S\) is then counted \(j\) times. Consequently, when both layers are central,
\[
b_s=\langle R_s,\Lambda_sR_{s+1}\rangle,\qquad
(\Lambda_s)_j=\sqrt{\left(1-\frac j{s+1}\right)\left(1-\frac j{n-s}\right)}.
\]
Here permutation invariance identifies the layer and edge averages just computed with the variance and covariance of each individual edge.

**Controlling the normalization.** Write \(a(u,v)\) for the angle between nonzero vectors divided by \(\pi\). It satisfies the triangle inequality and \(a(u,v)\le \|\widehat u-\widehat v\|/2\) for unit normalizations. The edge disagreement probability is the normalized angle between
\[
(R_s,0)\quad\text{and}\quad
(\Lambda_sR_{s+1},\sqrt{I-\Lambda_s^2}\,R_{s+1}).
\]
Replacing the second vector by \((R_{s+1},0)\) costs at most \(\sqrt{(1-\min_j(\Lambda_s)_j)/2}\) in normalized angle, by the unit chord bound. On a central edge, \(1-(\Lambda_s)_j\le j/(s+1)+j/(n-s)\le8d/n\), so the cost is at most \(2\sqrt{d/n}\).

The key is to freeze **only the lift weights**, not the evaluation variance. Set \(m=\lfloor n/2\rfloor\), \(\delta_s=s-n/2\), and
\[
Q(t)=(\sqrt{w_j(m)}H_j(t))_{j=0}^d.
\]
This is a vector polynomial of degree at most \(d\). On central layers, \(R_s=A_sQ(s)\), where the diagonal entries of \(A_s\) satisfy
\[
(A_s)_j^2=\prod_{a=0}^{j-1}
\left(1-\frac{\delta_s^2-\delta_m^2}{(m-a)(n-m-a)}\right).
\]
Each factor lies in \([0,1]\), and each denominator is at least \(n^2/16\). Bounding one minus the product by the sum of the deficits gives \(\|I-A_s\|\le16d\delta_s^2/n^2\). Since \(R_s\ne0\), the normalization inequality
\(\|\widehat{A_sQ}-\widehat Q\|\le2\|(A_s-I)Q\|/\|Q\|\) gives
\[
a(R_s,Q(s))\le16d\delta_s^2/n^2.
\]
In particular this estimate needs **no lower bound on \(v_s\)** other than positivity.

The sum of \(a(Q(s),Q(s+1))\) over central edges is at most \(d\). To see this, project \(Q(t)\) onto an independent standard Gaussian vector. The resulting scalar polynomial is almost surely nonzero at every central integer, since \(Q(s)\ne0\) there. Each sign change costs a distinct real root in an open unit interval, and its probability is exactly the normalized angle. Taking expectations gives the claim.

Finally, the edge weights in the sensitivity formula are \(n\Pr[B=s]\) for \(B\sim\mathrm{Bin}(n-1,1/2)\). Their maximum is at most \(\sqrt n\): the peak probability is \(c_m=\binom{2m}{m}/4^m\), and \((2m+1)c_m^2\le1\) follows by induction from \(c_m/c_{m-1}=(2m-1)/(2m)\). The polynomial angles therefore contribute at most \(d\sqrt n\), and the lift-angle cost contributes at most \(2\sqrt{nd}\). Since \(\mathbb E[\delta_B^2+\delta_{B+1}^2]=n/2\), the two normalization errors contribute at most \(8d\). A noncentral edge has \(\delta_B^2+\delta_{B+1}^2\ge n^2/16\), so its total weight is at most \(8\). This proves the displayed bound.

The obstruction is specific to the Gaussian expectation: symmetrizing the covariance of a deterministic polynomial preserves averaged evaluation products, **not** its sign disagreements. Thus the line rules out the proposed covariance witness but leaves `P` undecided.
