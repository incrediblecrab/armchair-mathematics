REPORT:

Neither `answer_P` nor `answer_notP` was proved. The Hall reduction works, but **the unmatched slot does not exclude a shortest marked cycle**. In a Lean-checked ten-vertex graph, at every vertex of a shortest marked triangle, *any* right vertex can be the unmatched one after omitting *any* outneighbor. The same example satisfies the simultaneous pruning condition on all its bad rows. It is not a counterexample to `P`: its other five vertices are good.

**What Hall gives.** Choose a hypothetical counterexample with the fewest arcs on its vertex set; minimality in the number of vertices alone does not justify pruning. Write \(F=N_1^+(v)\), \(S=N_2^+(v)\), and \(C(T)=T\cup\bigcup_{u\in T}N_1^+(u)\). Keeping precisely the arcs from \(v\) into a proper subset \(T\subsetneq F\) leaves every other first neighborhood unchanged and can only shrink its second neighborhood. Thus the newly good vertex must be \(v\). Its new first and second neighborhoods are \(T\) and \(C(T)\setminus T\): asymmetry rules out a two-step return to \(v\). Consequently
\[
 |C(T)|\ge 2|T|\quad(T\subsetneq F),\qquad
 |C(F)|=|F|+|S|=2|F|-g,\quad g=|F|-|S|>0.
\]
Taking \(T=F\setminus\{x\}\) gives \(g\le2\). Turn 3 contains the compiled Lean text of `HallAttack.subset_inequality`, `range_full`, and `match_slots`. The last lemma matches **any** collection of at most \(|C(F)|\) left slots, with two slots available per owner in \(F\). Indeed, a subset of slots supported on \(U\subsetneq F\) has at most \(2|U|\le|C(U)|\) elements; one supported on all of \(F\) satisfies Hall by the assumed cap.

At a marked arc \(v\to x\), \(g=1\). Matching both slots of every owner in \(F\setminus\{x\}\) uses \(2|F|-2\) of the \(2|F|-1\) rights. **A specified right \(y\) can be left unmatched if and only if it belongs to no \(C(U)\) with \(U\subseteq F\setminus\{x\}\) and \(|C(U)|=2|U|\).** Indeed, removing \(y\) breaks Hall exactly when it reduces an equality to a strict deficit. `HallSlack.avoid_iff` and `tight_union` compiled in turn 5. Turn 18's `HallAlternating.alternating_certificate` gives the path interpretation: for a fixed matching, the rights unreachable from the exposed right by alternating exchanges are exactly the rights covered by the largest tight owner set. Thus the test accounts for all alternating paths, not just paths of a bounded length.

**Why the cycle test fails.** Use vertices \(0,\ldots,9\), with \(a\to b\) when \(b-a\bmod 11\in\{1,3,4,5,9\}\). The five vertices \(H=\{0,2,3,4,8\}\) have \((d_1,d_2)=(5,4)\); the other five have \((4,5)\). Every arc from \(H\) is marked, every vertex has a marked predecessor, and \(0\to3\to8\to0\) is a shortest marked cycle. Deleting this triangle even rescues a previously bad outside vertex: vertex \(2\) is left with first neighbors \(\{5,6,7\}\) and second neighbors \(\{1,4,9\}\).

At each \(v\in H\), every **nonempty** proper subset of \(F\) satisfies *strict* Hall. So after any owner is omitted, there is no nonempty tight set. All nine rights are exposable, including the omitted cycle successor. Here are the decisive finite checks, with their compiled Lean text in the `HallPaley` context of turn 16 (`ball` is \(C\)):

```lean
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide
```

Turn 16 also proves `HallPaley.joint_pruning`: **every nontrivial simultaneous deletion of arcs with tails in \(H\) makes at least one changed vertex good**. To see why, let \(G(v)\) be the retained row. If a changed \(v\) retains a neighbor outside \(H\), the unchanged rows of those outside neighbors, together with \(G(v)\), already cover at least \(2|G(v)|\) rights (`low_intermediate_suffices`). Otherwise choose a changed \(v\) minimizing \(|G(v)|\). Its retained row lies among its two high outneighbors. If empty, \(v\) is good. If nonempty, it contains a vertex \(u\) with no arc back into \(G(v)\), since an oriented graph on at most two vertices has a sink. If \(u\) was changed, minimality gives \(|G(u)|\ge |G(v)|\); if unchanged, \(|G(u)|=5\). All of \(G(u)\) consists of exact second neighbors of \(v\), proving the claim. Thus even joint pruning restricted to these rows does not distinguish the example from the proposed obstruction.

**A restriction that still uses other rows.** Let \(M\subseteq F\) be the redundant intermediates: deleting one of them as an intermediate loses no member of \(S\). Each \(x\in F\setminus M\) has a private witness in \(S\) reached through \(x\) alone. For every nonempty \(A\subseteq F\), turn 17's `HallRoot.cut_bound` proves
\[
 g\le |A\cap M|+|A\cap C(F\setminus A)|.
\]
Indeed, removing \(A\) loses distinct private witnesses for the \(|A\setminus M|\) nonredundant owners, and also loses the \(|A\setminus C(F\setminus A)|\) uncovered vertices of \(A\). These losses are disjoint, while Hall bounds their sum by \(2|A|-g\). In particular every vertex of \(F\) is reachable inside \(F\) from \(M\): the set of unreachable vertices would have both terms on the right zero.

There is also a degree constraint not tested by looking only at marked rows. At a **minimum-outdegree** vertex \(v\), put \(d=|F|\) and \(n=|F\setminus M|\). For \(u\in F\), the private witnesses of \((F\setminus M)\setminus\{u\}\) are disjoint from \(N_1^+(u)\setminus F\), and both sets lie in \(S\). Hence \(u\) has at least \(g+n-\mathbf 1_{u\notin M}\) outneighbors inside \(F\), using \(d_1(u)\ge d\). Summing counts each internal arc once, giving
\[
 (d-1)n+dg\le \binom d2.
\]
The private-witness and individual degree bounds are kernel-checked in turn 12; the displayed sum is their counting consequence. The minimum-degree hypothesis matters: the marked vertices in the ten-vertex example are **not** of minimum outdegree.

The other compiled pruning lemmas are in turns 7, 10, and 14: they bound cover loss under joint deletion, force a marked predecessor in each nonempty successor-closed part of an in-neighborhood, and bound the number of unique-intermediate blockers in a changed row. The proposed stronger exchange lemma in turn 19 did **not** compile (`Unknown identifier b` after substitution); no conclusion here uses it. The local unmatched-slot route is blocked by the explicit triangle. What remains missing is a way to use badness of the *other* rows, or the minimum-degree constraint, to force an incompatibility across vertices.
