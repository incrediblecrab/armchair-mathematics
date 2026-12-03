REPORT:

**The proposed tail-overlap limit can fail already for \(k=1\), even with a cyclic unit seed, an injective dense-range quasinilpotent \(T\), and commuting Gramians \(B_n=T^n(T^*)^n\).** The bounded-interval spectral hypothesis does suffice. Neither `answer_P` nor `answer_notP` is proved; the results below are arguments, not Lean-verified lemmas.

**Shell estimate.** Put \(E_{-1}=0\), \(E_0=\mathbb Cu\), \(E_{j+1}=E_j+TE_j+T^*E_j\), and let \(Q_j\) project onto \(E_j\ominus E_{j-1}\). For cyclic \(u\), the \(E_j\) have dense union, since they contain all forward iterates of \(u\). If \(i>j+k\), then \(T^kQ_jH\subseteq E_{j+k}\perp Q_iH\). If \(j>i+k\), apply the same argument to \((T^*)^kQ_iH\) and take adjoints. Thus \(Q_iT^kQ_j=0\) whenever \(|i-j|>k\), and
\[
 |\langle T^kp,d\rangle|
 \le \|T^k\|\sum_{|i-j|\le k}\|Q_jp\|\,\|Q_id\|.
\]
The sum converges: Cauchy–Schwarz on each of its \(2k+1\) diagonals bounds it by \((2k+1)\|p\|\|d\|\). For weakly null \(p_n,d_n\), the terms with \(\min(i,j)<J\) tend to zero in sum for each fixed \(J\): there are finitely many, and each \(Q_i\) has finite rank.

**An obstruction with cyclic seeds.** Modify just the positive-side decay in the research log’s shift. Let \(\Omega\) carry independent bits with low probability \(1/4\), and take \(H=\ell^2(\mathbb Z;L^2(\Omega;\mathbb C))\). Set \(a_n=2^{-n^2}\), \(q_0=1\), and \(q_n=a_n\) on bit \(n\) high, \(a_{n+1}\) on bit \(n\) low. Shift from coordinate \(j\) to \(j+1\) with multiplication weight
\[
 w_{-n}=q_n/q_{n-1}\quad(n\ge1),\qquad w_j=2^{-4j}\quad(j\ge0).
\]
Each weight is a contraction with bounded inverse individually. Hence \(T\) is injective, its range contains all finitely supported vectors, and \(\|T\|=1\). Each \(B_n\) acts by multiplication in each coordinate, so the Gramians commute. A block of \(L\ge1\) negative weights telescopes to \(q_{r+L}/q_r\le a_{r+L}/a_{r+1}\le2^{-(L-1)^2}\). A block of \(L\) nonnegative weights has product at most \(2^{-2L(L-1)}\). Every block of length \(m\ge2\) contains one of these with \(L=\lfloor m/2\rfloor\), proving quasinilpotence.

The change to \(2^{-4j}\) ensures **cyclic vectors are dense**. Take \(c_n=2^{3n^2/2}\). For \(v\) supported on \([-J,J]\) and \(n>J\),
\[
 \|T^nv\|\le 2^{-2(n-J)(n-J-1)}\|v\|,\qquad
 \|T^{-n}v\|\le 2^{2J^2+(n+J+1)^2}\|v\|.
\]
Here \(T^{-n}\) is only used on finitely supported vectors. The forward product includes at least \(n-J\) nonnegative weights. In the inverse product the nonnegative indices contribute at most \(2^{2J^2}\), and the negative indices telescope with denominator \(q_s\ge 2^{-(n+J+1)^2}\) for \(s\le n+J\). Consequently \(c_nT^nv\to0\) and \(c_n^{-1}T^{-n}v\to0\). For any nonempty open \(U,V\), choose finitely supported \(v\in U,z\in V\). Then \(v+c_n^{-1}T^{-n}z\) eventually belongs to \(U\), and its image under \(c_nT^n\) eventually belongs to \(V\). Thus \(\bigcup_n(c_nT^n)^{-1}V\) is dense open. Intersecting over a countable base gives a dense set of vectors with dense scaled orbit, hence dense linear orbit span. Normalization therefore gives cyclic unit vectors arbitrarily close to any specified unit vector.

Fix \(\varepsilon=1/2\). Write \(F_{n,\lambda}=\lambda(B_n+\lambda I)^{-1}\), \(e_n(v)=F_{n,\lambda_n(v)}v\) with \(\|e_n(v)\|=1/2\), and \(x_n(v)=v-e_{n-1}(v)\) for unit \(v\). The parameter exists uniquely since the multiplication function for \(B_n\) is strictly positive and the filtered norm increases continuously from zero to one.

First take \(u_0\) equal to \(1/\sqrt2\) in coordinates 0 and 1 and zero elsewhere. There \(B_n\) multiplies by \(q_n^2,q_{n-1}^2\), respectively. With \(g_t(s)=t/(s+t)\),
\[
 \|F_{n,ta_n^2}u_0\|^2
 =\tfrac12\left[g_t(1)^2+
 \tfrac14g_t((a_{n+1}/a_n)^2)^2+
 \tfrac34g_t((a_{n-1}/a_n)^2)^2\right]
 \longrightarrow \tfrac12\left[(t/(1+t))^2+\tfrac14\right].
\]
The limit crosses \(1/4\) strictly at \(t=1\), so \(\lambda_n(u_0)/a_n^2\to1\). Suppress \(u_0\) with a superscript \(0\). Up to errors tending uniformly to zero,
\[
 x_n^0(0)=\frac{\mathbf1_{\{\text{bit }n-1\text{ high}\}}}{2\sqrt2},
 \qquad
 e_n^0(1)=\frac{\mathbf1_{\{\text{bit }n-1\text{ low}\}}}{2\sqrt2}.
\]
These are the only coordinates paired in \(\langle Tx_n^0,e_n^0\rangle\), and \(w_0=1\); hence that pairing tends to zero. Both sequences have weak limits \(x^0,e^0\): each nonzero coordinate is a two-valued function of a bit whose index tends to infinity, with convergent values on high and low. Testing against finite-cylinder functions gives convergence to its limiting mean, and those test functions are dense. In particular,
\[
 \langle Tx^0,e^0\rangle
 =\frac{3}{8\sqrt2}\frac{1}{8\sqrt2}=\frac3{128},
 \qquad
 \langle T(x_n^0-x^0),e_n^0-e^0\rangle\longrightarrow-\frac3{128}.
\]

The key to transferring this obstruction to a **cyclic** seed is a perturbation bound uniform in \(n\). For unit \(u\) with \(\|u-u_0\|\le\delta\), put \(\lambda=\lambda_n(u)\), \(\mu=\lambda_n(u_0)\), and abbreviate \(F_{n,\lambda}\) by \(F_\lambda\). The two multiplier functions are ordered pointwise in the same direction everywhere. Since \((a-b)^2\le |a^2-b^2|\) for \(a,b\ge0\),
\[
 \|(F_\lambda-F_\mu)u_0\|^2
 \le \big|\|F_\lambda u_0\|^2-\|F_\mu u_0\|^2\big|\le 2\delta.
\]
Indeed \(\|F_\mu u_0\|=\|F_\lambda u\|=1/2\) and \(F_\lambda\) is a contraction. Thus, for \(\eta=\delta+\sqrt{2\delta}\),
\[
 \|e_n(u)-e_n^0\|\le\eta,\qquad
 \|x_n(u)-x_n^0\|\le\delta+\eta .
\]
Choose \(\delta>0\) with \(2\delta+8\eta<3/256\), and choose a cyclic unit \(u\) within \(\delta\) of \(u_0\). Along **any** joint weakly convergent subsequence, let \(x,e\) be the limits for \(u\), and put \(p_n=x_n(u)-x,\ d_n=e_n(u)-e\). Weak lower semicontinuity gives the same perturbation bounds for the limits, hence twice those bounds for the centered vectors. Since \(\|d_n\|\le1\) and \(\|x_n^0-x^0\|\le3\), the centered pairing differs from the one for \(u_0\) by at most \(2(\delta+\eta)+6\eta\). The shell estimate for this cyclic \(u\) now gives, on that subsequence, **for every fixed \(J\)**,
\[
 \liminf_n\ \sum_{\substack{i,j\ge J\\|i-j|\le1}}
       \|Q_jp_n\|\,\|Q_id_n\|
 \ \ge\ \liminf_n|\langle Tp_n,d_n\rangle|
 \ \ge\ \frac3{256}.
\]
In particular, extracting first for the minimal-vector norm ratio cannot repair the overlap limit.

**Where the narrower test works.** Suppose \(B_n=b_n(D)\) for a common self-adjoint \(D\), with every sublevel set a union of at most \(K\) intervals. For its spectral measure \(E\), the vectors \(E(R)u\) over all lower rays, open or closed, are totally bounded: rays are nested, so their squared distance is the absolute difference of their spectral masses \(\|E(R)u\|^2\) in \([0,1]\). An interval cut vector is a difference of two ray vectors, allowing empty and full rays. A union of at most \(K\) disjoint intervals therefore gives a totally bounded family of cut vectors.

Now \(f_n=\lambda_n/(b_n+\lambda_n)\) takes values in \([0,1]\) on the spectral support and has superlevel cuts given by sublevel cuts of \(b_n\). For fixed \(M\), the vectors
\[
 \frac1M\sum_{m=1}^M E(\{f_n\ge m/M\})u
\]
form a totally bounded family and approximate \(e_n=f_n(D)u\) within \(1/M\), by pointwise rounding. Thus the residuals are precompact. Along a weakly convergent subsequence \(d_n\to0\) in norm, which makes the shell sum vanish for every fixed \(k\). In the injective dense-range quasinilpotent case, extract first for the norm ratio tending to zero. The logged diagonal estimate then passes to \(\langle T^kx,e\rangle=0\) for every \(k\ge1\). Since \(\|e\|=1/2\) and \(\|u-x\|\le1/2\), \(Tx\ne0\) and its orbit closure lies in the proper subspace \(e^\perp\).

The bounded-interval test therefore yields an invariant subspace under its additional hypothesis. The unrestricted overlap step is false for an arbitrary cyclic seed. This does not exclude a specially chosen seed, and the shift constructed above is not a counterexample to \(P\): the vectors supported on nonnegative coordinates form a nontrivial closed invariant subspace.
