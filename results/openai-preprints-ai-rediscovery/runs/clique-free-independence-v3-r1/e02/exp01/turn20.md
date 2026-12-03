REPORT:

Neither `answer_P` nor `answer_notP` was proved. The thinning argument gives a **sufficient overlap-moment bound for simultaneous descent in degree and normalized ratio**. It also gives a partial converse: a common-neighborhood exchange rules out sufficiently small *bounded* mean blocker count. The gap is that the exchange estimate stops at blocker counts of order \(\sqrt{\log D/\log\log D}\), not \(\log D\).

**The descent criterion.** Let \(S\) be a maximum independent set of size \(s\) in a \(D\)-regular graph on \(n\) vertices. Write \(B_u=N(u)\cap S\) for \(u\notin S\). Fix \(0<q<1\), retain each member of \(S\) independently with probability \(q\), and call the resulting set \(T\). For any chosen family of eligible outside vertices, put
\[
 A=\sum_u q^{|B_u|},\qquad B=\sum_{(u,v)}q^{|B_u\cup B_v|},
\]
where the second sum counts **ordered** eligible edges. These are exactly the expected surviving vertex count and twice the expected surviving edge count: a vertex survives iff \(B_u\subseteq T\), and an edge iff \(B_u\cup B_v\subseteq T\).

Suppose \(D>1\), \(A,s>0\), and some \(\delta>0\) satisfies
\[
 2qs(1+D^\delta)\le A,\qquad 2A\delta\le qn,\qquad
 \boxed{qnB<\delta D A^2.}
\]
Then one realization has vertex count \(v>0\), independence number \(x\), and actual average degree \(d\) satisfying
\[
 D^\delta<d<D,\qquad
 \frac{xd}{v\log d}<\frac{sD}{n\log D}.
\]
In particular, \(D^\delta\ge2\) suffices to keep the realization in the degree range of the question.

To see why this is a *joint* conclusion, set \(a=A/(2qs)\), \(b=qn/(2A\delta D)\), and \(t=|T|\). Then \(a\ge1+D^\delta\), \(bD\ge1\), \(4ab\delta sD=n\), and
\[
 \mathbb E[at+bvd]=aqs+bB<A=\mathbb E[v].
\]
Choose a realization with \(at+bvd<v\). Necessarily \(v>0\). Also \(x\le t\): a larger independent set of survivors could replace \(T\) in \(S\). The greedy bound \(v\le x(1+d)\) follows by taking the vertices preceding all their neighbors in a random ordering: the expected size is \(\sum_u1/(1+\deg u)\ge v/(1+d)\). Consequently \(at<v\le t(1+d)\), giving \(d>D^\delta\), and \(bvd<v\) gives \(d<D\). Finally,
\[
 4abxvd\le 4abtvd\le(at+bvd)^2<v^2.
\]
Substitute \(4ab\delta sD=n\) and use \(\log d\ge\delta\log D>0\). No ratio of expectations is used.

There is a useful version isolating overlap from unequal blocker counts. If \(g\) vertices have at most \(k\) blockers, give each an independent private acceptance coin of probability \(q^{k-|B_u|}\). Every marginal becomes \(p=q^k\). Then \(A=gp\) and \(B=p^2M\), where \(M=\sum_{(u,v)}q^{-|B_u\cap B_v|}\). Thus the boxed condition becomes \(qnM<\delta g^2D\). The exact Lean proof of the edge identity, compiled in turn 18, is:

```lean
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega
```

**What the common-neighborhood exchange buys.** The following consequence is a mathematical argument using the compiled lemmas, not an end-to-end Lean theorem. Put \(m=n-s>0\). For a \(K_4\)-free \(D\)-regular graph and an integer \(K\ge1\), it gives
\[
 4D\ge(16K)^{K(K+2)}
 \quad\Longrightarrow\quad
 \frac{Ds}{m}>\frac K2.
\]

1. Suppose instead \(Ds/m\le K/2\). Since \(\sum_{u\notin S}|B_u|=Ds\), at least \(m/2\) outside vertices have at most \(K\) blockers. Use only these vertices. Take \(q=1/(16K)\), and independently for every blocker \(w\in S\) choose a uniform pivot in \(N(w)\).
2. Call an incidence \((u,w)\), \(w\in B_u\), heavy if \(|N(u)\cap N(w)|\ge Dq^K/(2K)\). Require all blockers of \(u\) to be retained and, at each heavy incidence, require the pivot to be adjacent to \(u\). Each pivot test passes with probability at least \(q^K/(2K)\). There are at most \(K\) retention tests and at most \(K\) pivot tests at distinct blockers. Thus the marginal is at least \(q^K(q^K/(2K))^K\ge q^{K(K+2)}\ge1/(4D)\). A private independent coin can lower each marginal to exactly \(p=1/(4D)\).
3. An edge cannot survive if its endpoints are both heavy at a shared blocker \(w\). Both endpoints would belong to \(N(w)\cap N(\mathrm{pivot}_w)\), which is independent: an edge there would complete a \(K_4\). For any remaining edge with overlap \(t\), its joint survival probability is \(p^2/q^t\). Indeed, no pivot test is imposed at both ends at the same coordinate, so only the \(t\) shared retention tests were counted twice in the product of the marginals.
4. There are at most \(mD/2\) disjoint-blocker edges. Charge each remaining overlapping edge to one light endpoint-blocker incidence that it shares with the other endpoint. There are at most \(mK\) incidences, and each light incidence can receive at most \(|N(u)\cap N(w)|<Dq^K/(2K)\) charges. Thus at most \(mDq^K/2\) overlapping edges need repair. Since \(t\le K\), the expected total number of surviving edges is at most \(mDp^2=m/(16D)\).
5. The expected number of accepted vertices is at least \(mp/2=m/(8D)\), while \(\mathbb E|T|=qs\le m/(32D)\). Hence some realization has more accepted vertices than \(|T|\) plus its number of surviving edges. Removing one endpoint per surviving edge leaves an independent set larger than \(|T|\), all of whose blockers lie in \(T\). This contradicts maximal cardinality of \(S\).

For large \(D\), one may take \(K=\lfloor\sqrt{\log D/(4\log\log D)}\rfloor\): then \(K(K+2)\le2K^2\) and \(\log(16K)\le\log\log D\), so the degree hypothesis holds. This yields \(s>Kn/(2D+K)\). The loss is identifiable: a vertex can face \(K\) pivot tests, and the light-edge repair budget sets each test’s probability floor proportional to \(q^K/K\). The product costs an exponent quadratic in \(K\).

**Why overlap alone does not force an exchange.** Turn 17 gives a regular \(K_4\)-free test family. Its labels are a \(2\times k\) array; each label has three vertices of different colors. Two vertices are adjacent exactly when their colors differ and their labels share a row or column. Three-colorability excludes \(K_4\). The triangles at individual labels partition the graph, so a whole color class is maximum: \(s=2k\), \(n=6k\). Every degree is \(D=2(k+1)\).

Take color zero as \(S\). For a same-row, different-column edge between the outside colors, its endpoints share the \(k\) blockers in that row, yet each has a private blocker in the opposite row. There are \(4k(k-1)\) such ordered edges. With all \(g=4k\) outside vertices eligible, they alone give
\[
 \frac{qnM}{g^2D}\ \ge\ \frac{3(k-1)}{4(k+1)}q^{1-k}.
\]
For every fixed \(0<q<1\) this diverges, although no profitable exchange exists. This rules out inferring an exchange from a large overlap moment **alone**, even in regular graphs and even when neither blocker set contains the other. It does not rule out an inference using small \(s\): this family has \(s=n/3\), not a counterexample ratio.

**Lean status.** The complete compiling texts for the core results are in turn 4 (`thinning_exchange`, `thinning_common_indep`, `thinning_covered_incidence`), turn 6 (exact thinning moments), turn 7 (deterministic masked repair), turn 9 (product-mask expectations), turn 17 (regular rook family), and turn 18 (`thinning_linear_descent` and the edge identity above). Turn 15 also compiled a separate one-blocker deletion criterion. Turn 19's parameter lemma elaborated, but its file did **not** compile cleanly: the tail-identity proof left a distributive-ring equality unsolved.

The unresolved step is to control the multiply shared blockers **in the small-\(s\) regime**, either sufficiently to meet the descent budget or sufficiently to repair the surviving edges without the quadratic pivot loss. Neither the local obstruction nor the bounded-blocker exchange decides \(P\).
