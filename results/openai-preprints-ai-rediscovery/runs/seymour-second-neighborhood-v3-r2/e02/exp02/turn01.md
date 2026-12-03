REPORT:

Neither `answer_P` nor `answer_notP` was proved. I obtained the proposed inverse-matrix test and a **coupled deletion inequality**: the nonnegative residual from any outgoing subset deletion must itself satisfy a reverse inequality for *each* arc deleted. The argument is over the rationals; I did not compile a Lean proof.

**Minimal weighted obstruction.** Write \(N(v)\) and \(T(v)\) for the first and second neighborhoods, and let \(M_{v,*}=(\mathbf1_{N(v)}-\mathbf1_{T(v)})^T\). If \(P\) fails, there is a template with rational \(w>0\) and \(Mw>0\): take the counterexample with \(w=\mathbf1\). Conversely, such weights give a counterexample by clearing denominators and applying `templateBlowup_cards`. Choose a weighted obstruction minimizing first the number of vertices, then the number of arcs.

Suppose \(Mz\ge0\) and some \(z_i<0\). Set
\[
t=\min_{i:z_i<0}\frac{w_i}{-z_i},\qquad x=w+tz.
\]
Then \(x\ge0\), some coordinate vanishes, and \(Mx\ge Mw>0\), so its support is nonempty. On the induced graph on that support, every surviving row keeps all its first-neighbor mass and can only lose second-neighbor mass. The restricted weights thus give a smaller obstruction. Consequently \(Mz\ge0\) implies \(z\ge0\). Applying this to both signs of a kernel vector proves invertibility; applying it to each column of \(H=M^{-1}\) proves \(H\ge0\).

Reversal has matrix \(M^T\), since both arcs and exact-distance-two pairs transpose. Its inverse \(H^T\) is nonnegative with no zero row, so \(H^T\mathbf1>0\) is a weight vector with gap vector \(\mathbf1\). Thus the reversal is also a weighted obstruction attaining both minima.

**Subset test.** Retain exactly \(S\subsetneq N(v)\) among the arcs out of \(v\), leaving all other arcs untouched. Write \(M_S\) for the new matrix and \(C(S)=S\cup\bigcup_{a\in S}N(a)\). The new second neighborhood of \(v\) is \(C(S)\setminus S\): all retained two-step paths go through \(S\), and none returns to \(v\) by asymmetry. The new row is therefore \(c_S^T=(2\mathbf1_S-\mathbf1_{C(S)})^T\). Outside row \(v\), \(M_S\ge M\) entrywise: first neighbors do not change and second neighbors can only disappear.

For each \(j\) and positive rational \(\varepsilon\), \(x=H(e_j+\varepsilon\mathbf1)>0\) has strictly positive old gaps. Every new gap other than \(v\)'s is still positive, so arc minimality forces \(c_S^Tx\le0\). Taking \(\varepsilon\) down to zero gives
\[
F_S:=-c_S^TH\ \ge 0
\]
entrywise. The same test holds with \(H^T\) and the reversed neighborhoods. One consequence is that the out-neighborhoods form an antichain: if \(N(a)\subsetneq N(v)\), taking \(S=N(a)\) gives \(c_S^TH=M_{a,*}H=e_a^T\), impossible. Equal neighborhoods at distinct vertices would give identical rows of \(M\). Reversal gives the in-neighborhood antichain as well.

**Single arc and coupling.** For an arc \(v\to u\), let \(Q\) be the old second neighbors of \(v\) whose only intermediate vertex is \(u\). Let \(R\) be the old second predecessors of \(u\) whose only intermediate vertex is \(v\). Put \(k=1+\mathbf1[\exists a,\ v\to a\to u]\). Deleting just this arc changes row \(v\) by \(\mathbf1_Q^T-k e_u^T\): it loses \(u\) as a first neighbor, loses \(Q\) as second neighbors, and gains \(u\) as a second neighbor exactly when the alternate path exists. The forward and reversed tests therefore give
\[
kH_{uj}\ge \mathbf1[j=v]+\sum_{b\in Q}H_{bj},
\qquad
kH_{iv}\ge \mathbf1[i=u]+\sum_{a\in R}H_{ia}.
\]
In particular \(H_{uv}\ge1/k\ge1/2\) on every arc \(v\to u\).

Now let \(S\) be **any** retained subset at \(v\) omitting \(u\). The reverse single-arc inequality gives a test vector
\[
x=kHe_v-H\mathbf1_R\ \ge e_u,\qquad Mx=k e_v-\mathbf1_R.
\]
For every \(i\in R\), the subset deletion removes \(u\) from \(T(i)\), since it destroys the unique path through \(v\). Thus row \(i\) gains at least \(x_u\ge1\), canceling its old gap of \(-1\). Every other row outside \(v\) had zero old gap and cannot lose mass in its gap. Hence \((M_Sx)_i\ge0\) for all \(i\ne v\). If \(c_S^Tx>0\), adding a sufficiently small positive rational multiple of \(w\) to \(x\) would preserve that strict inequality, make the weights positive, and make all other gaps strict because \((M_Sw)_i\ge(Mw)_i>0\) there. This contradicts arc minimality. Substituting \(x\) into \(c_S^Tx\le0\) proves the coupled test
\[
\boxed{\quad k(F_S)_v\ \ge\ \sum_{a\in R}(F_S)_a.\quad}
\]
For single-arc deletion, expanding \(F_S\) and using \(v\notin R\) gives the scalar condition
\[
k^2H_{uv}+\sum_{b\in Q,\ a\in R}H_{ba}
\ \ge\
k\left(1+\sum_{b\in Q}H_{bv}+\sum_{a\in R}H_{ua}\right).
\]

This line gives an exact rejection test for candidate minimal templates. The unresolved step is global: I have neither ruled out such an inverse at every order nor exhibited one. An actual template with nonnegative inverse would suffice for the negative direction, since \(H\mathbf1\) would supply its positive weights.
