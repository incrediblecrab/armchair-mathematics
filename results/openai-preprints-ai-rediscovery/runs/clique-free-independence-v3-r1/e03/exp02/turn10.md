REPORT:

Neither `answer_P` nor `answer_notP` is proved. The expansion argument gives a quantitative obstruction: at the least failing \(r\), almost every vertex of a regular counterexample would have a radius-two ball of size \(D^{2-o(1)}\). Moreover, that ball would contain an induced subdivided star with \(D^{1-o(1)}\) branches. The obstruction does not give a contradiction.

**Finite bound.** Put \(t=r-1\ge3\), and assume the proposed independence bound holds for \(K_t\)-free graphs with constant \(0<c_t\le1\). Let \(G\) be \(K_r\)-free with maximum degree at most \(D\ge2\), and write \(s=\alpha(G)\). For any \(2\le M\le D\) and \(L>0\), all but at most
\[
Ls+\frac{12sD}{c_t\log(6M)}
\]
vertices \(v\) lie in a \((t-1)\)-clique \(F\) with an independent common-neighbor set \(J\) satisfying
\[
|J|>(t-1)\frac{D}{M^{t-1}},
\qquad
|B_2(v)|>L|J|.
\]
Here is the argument, including why the clique count applies **after** extracting the core.

1. Choose a largest independent \(I\) satisfying \(|N[I]|\le L|I|\); the empty set is eligible. Put \(U=V\setminus N[I]\). At most \(Ls\) vertices were removed. Every nonempty independent \(J\subseteq U\) satisfies \(|N_U[J]|>L|J|\): otherwise \(I\cup J\) is independent, and its closed neighborhood is contained in \(N[I]\cup N_U[J]\), contradicting the choice of \(I\).

2. Let \(A\) consist of vertices of \(U\) lying in at most \((D/M)^{t-1}\) copies of \(K_t\) in \(G[U]\). Then \(G[A]\) contains at most \(|A|(D/M)^{t-1}/t\) such cliques. Sample vertices of \(A\) independently with probability \(p=M/D\). The expected sampled order is \(p|A|\), and the expected number of surviving \(t\)-cliques is at most \(p|A|/t\). The expected sum of sampled degrees is at most \(p^2D|A|\), so the expected number of vertices of sampled degree exceeding \(6M\) is at most \(p|A|/6\). Delete these vertices and one vertex from each surviving clique. Since \(t\ge3\), some outcome leaves a \(K_t\)-free graph \(H\) of order at least \(p|A|/2\) and maximum degree at most \(6M\).

3. If \(H\) has average degree \(d\ge2\), then \(\log d/d\ge\log(6M)/(6M)\): the minimum on \([2,6M]\) is at an endpoint, and \(\log 4/4=\log 2/2\). If \(H\) is nonempty and \(d<2\), the random-order independent set of vertices preceding all their neighbors has expected size \(\sum_x1/(1+\deg x)\ge |H|/(1+d)>|H|/3\), which suffices as well. Hence
\[
s\ge c_t |H|\frac{\log(6M)}{6M}
  \ge \frac{c_t |A|\log(6M)}{12D}.
\]
This bounds the second exceptional set.

4. For \(v\in U\setminus A\), count a \(t\)-clique through \(v\) together with a distinguished vertex other than \(v\). Erasing the distinguished vertex leaves a \((t-1)\)-clique \(F\) through \(v\); the distinguished vertex can be any common neighbor of \(F\) in \(U\). There are at most \(\binom D{t-2}\le D^{t-2}\) candidate faces. Thus some face has more than \((t-1)D/M^{t-1}\) common neighbors. These form an independent set \(J\), since an edge in \(J\) completes \(F\) to \(K_{t+1}\). Since \(J\subseteq N_U(v)\), its expanding closed neighborhood lies in \(B_2(v)\).

For the reported regular counterexample reduction, write \(k=sD/n=o(\log D)\). Given any fixed \(0<\varepsilon<1\), take \(M=D^{\varepsilon/(t-1)}\) and \(L=D/(k\log D)\). The exceptional fraction is at most
\[
\frac1{\log D}+\frac{12k}{c_t\log(6M)}=o(1).
\]
Outside it, \(|J|>(t-1)D^{1-\varepsilon}\) and \(|B_2(v)|>(t-1)D^{2-\varepsilon}/(k\log D)\). Taking \(\varepsilon\) smaller than any prescribed exponent deficit proves the claimed two-step obstruction.

**Private branches.** More structure than volume follows. Forbid \(B=\bigcup_{f\in F}N[f]\), of size at most \((t-1)(D+1)\), and let \(N_i=N_U(i)\setminus B\) for \(i\in J\). Put \(a=\lfloor L/2\rfloor\). Choose \(S\subseteq J\) maximizing
\[
\left|\bigcup_{i\in S}N_i\right|+a(|J|-|S|).
\]
Comparison with \(S\setminus\{i\}\) shows each \(i\in S\) has at least \(a\) neighbors private to it among the selected centers. Comparison with \(J\), using \(|N_U[J]|>L|J|\), gives
\[
(D-a)|S|>(L-1-a)|J|-|B|.
\]
Indeed \(N_U[J]\subseteq J\cup B\cup\bigcup_{i\in J}N_i\), and \(|\bigcup_{i\in S}N_i|\le D|S|\).

In the counterexample regime \(L=D^{1-o(1)}\) and \(L=o(D)\); the latter follows from \(k\ge D/(D+1)\) by the random-order bound. Thus for \(|J|=D^{1-o(1)}\), there are \(D^{1-o(1)}\) selected centers. Keep exactly \(a\) private neighbors per center and choose one uniformly and independently from each group. The groups are disjoint, and there are at most \(a|S|D/2\) edges between groups. Each such edge survives with probability \(1/a^2\), so some choice has average degree at most \(D/a\). The random-order bound gives at least \(|S|/(1+D/a)=D^{1-o(1)}\) pairwise nonadjacent chosen leaves. Each sees only its own selected center and no vertex of \(F\). Together with their centers and \(v\), they induce the asserted subdivided star. This last deduction is mathematical, not an end-to-end Lean result.

**Lean results.** The exact proof text of `independent_expansion_core` is in turn 9, before the failing fan declaration. Turn 4 compiled the face-independence and two-step lemmas; turn 6 compiled the exact double count `link_extension_count` and the following extraction lemma:
```lean
theorem exists_large_rooted_face {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (v : V) (k b : ℕ)
    (h : (faceExtensions G U {v}).card.choose k * b <
      (linkCliques G U v (k+1)).card * (k+1)) :
    ∃ S ∈ linkCliques G U v k, b < (faceExtensions G U (insert v S)).card := by
  classical
  by_contra! hsmall
  rw [link_extension_count] at h
  have hsum := Finset.sum_le_card_nsmul (linkCliques G U v k)
    (fun S => (faceExtensions G U (insert v S)).card) b hsmall
  rw [nsmul_eq_mul] at hsum
  exact (not_lt_of_ge (hsum.trans
    (Nat.mul_le_mul_right b (linkCliques_card_le G U v k)))) h
```
Turn 8 compiled `sparseExits_bound`, `expanding_sparseExits`, and the deterministic sampling cleanup `volume_sample_cleanup`. Turn 9 elaborated `private_exit_pruning`, but **did not compile** `expanding_private_fan`: the filter-membership step inferred two non-definitionally-equal decidability instances. The sampling expectation and induced-star deductions above were not Lean-checked.

The line rules out a polynomial two-step volume deficit on any fixed positive fraction of vertices. What it lacks is a way to combine the independent sets from different roots: neither near-quadratic balls nor large private fans bound their overlap, and there is no upper bound on \(n\) that conflicts with the volume estimate.
