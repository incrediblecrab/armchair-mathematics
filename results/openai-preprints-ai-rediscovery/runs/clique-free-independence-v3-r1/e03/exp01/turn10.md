REPORT:

Neither `answer_P` nor `answer_notP` is proved. The thinning argument gives a stronger necessary condition than high clique counts at most vertices: **a hypothetical counterexample has an induced subgraph on \(n-o(n)\) vertices in which every vertex still lies in \(D^{t-1-o(1)}\) copies of \(K_t\), counted entirely inside that subgraph.** Here \(t=r-1\) for the least failing \(r\). The sampling, deletion, and clique-peeling lemmas compiled in Lean. The deduction using the lower-order independence bound is mathematical, not an end-to-end Lean theorem.

**Quantitative bound.** Assume the assertion for \(K_t\)-free graphs with constant \(c_t>0\), and put \(a_t=\min(c_t,1/4)\). Let \(G\) have maximum degree at most \(D>1\) and independence number \(s\). For every \(0<\varepsilon<1\), every vertex set \(W\) of size \(h\) spanning at most \(hD^{t-1-\varepsilon}\) copies of \(K_t\) satisfies
\[
h\ \le\ \frac{8(t-1)}{a_t\varepsilon}\,\frac{sD}{\log D}.
\tag{1}
\]

To prove this, set \(j=t-1\ge1\), \(B=D^{\varepsilon/j}\), and \(p=B/(4D)\). Thus \(1\le B\le D\) and \(0<p\le1/4\). Sample \(S\subseteq W\) with independent retention probability \(p\). If \(e_{\rm ord}(S)\) counts ordered adjacent pairs and \(q_t(S)\) counts \(t\)-cliques, consider the score
\[
|S|-\frac{e_{\rm ord}(S)}{B}-q_t(S).
\]
Its first term has expectation \(ph\). Its two costs have expectations at most
\[
\frac{p^2hD}{B}=\frac{ph}{4},
\qquad
p^t hD^{j-\varepsilon}=\frac{ph}{4^j}\le\frac{ph}{4},
\]
respectively. Choose a sample with score at least \(ph/2\). Deleting all vertices of sampled degree greater than \(B\) costs at most \(e_{\rm ord}(S)/B\) vertices. Deleting one vertex from each clique that still survives when processed costs at most \(q_t(S)\) more. The remainder \(H\) is induced, \(K_t\)-free, has maximum degree at most \(B\), and has at least \(ph/2\) vertices.

For any such \(H\),
\[
\alpha(H)\ \ge\ a_t |H|\frac{\log B}{B}.
\]
Indeed, if its average degree \(d\ge3\), apply the \(K_t\)-free hypothesis and use that \(\log x/x\) decreases on \([3,\infty)\), with \(d\le B\). If \(H\) is nonempty and \(d<3\), take the vertices preceding all their neighbors in a uniform random ordering. They are independent, and their expected number is \(\sum_v1/(1+\deg v)\ge |H|/(1+d)\ge |H|/4\) by Cauchy–Schwarz. This suffices since \(\log B/B\le1\); the empty case is immediate. Consequently
\[
s\ge\alpha(H)\ge \frac{a_tph}{2}\frac{\log B}{B}
=\frac{a_t\varepsilon}{8j}\frac{h\log D}{D},
\]
which proves (1).

**Why the conclusion holds inside one large core.** Start from any \(W_0\subseteq V(G)\). Put \(L=\lfloor D^{t-1-\varepsilon}\rfloor\) and repeatedly remove a vertex lying in at most \(L\) of the *current* \(t\)-cliques, until none remains. Write \(U\) for the remainder and \(A=W_0\setminus U\). Charge each original clique meeting \(A\) to its first removed vertex. It was still present at that deletion, so each removed vertex receives at most \(L\) charges. In particular, \(A\) spans at most \(L|A|\) cliques. Equation (1) therefore bounds the **total** number of deletions, not just the number of vertices initially eligible for deletion:
\[
|W_0\setminus U|
\le \frac{8(t-1)}{a_t\varepsilon}\frac{sD}{\log D}.
\]
Every vertex of \(U\) lies in more than \(L\) cliques contained in \(U\). For a hypothetical regular counterexample sequence, write \(\rho=sD/(n\log D)\to0\). Taking \(W_0=V(G)\) and \(\varepsilon=\sqrt{\rho}\) gives a single core with at most \(8(t-1)\sqrt{\rho}\,n/a_t\) omitted vertices and with more than \(\lfloor D^{t-1-\sqrt{\rho}}\rfloor\) internal \(t\)-cliques per vertex.

**What remains unresolved.** There is no contradiction from clique incidence alone. For example, the balanced complete \(t\)-partite graph with parts of size \(m\) is \(K_{t+1}\)-free, has \(D=(t-1)m\), and has \(m^{t-1}\) copies of \(K_t\) through every vertex. It is not a counterexample: its independence number is \(n/t\). The thinning argument controls the clique-sparse sets but gives no further independence estimate on the clique-rich core. It is a useful reduction, not a decision of \(P\).

**Lean record.** The exact helper proofs are in the turn-7 block (`thinning_select_features`, `thinning_graph_sample`, `thinning_prune`, `thinning_delete_sets`, `thinning_uniform_incidence`) and the turn-9 block (`thinning_cliqueFree_induce`, `thinning_degree_induce`, `thinning_peel`). Both blocks exited 0. The turn-8 block was not a clean compilation; the two induced-graph proofs were corrected in turn 9. The two main checked lemmas, with the helper names from those blocks, are:

```lean
theorem thinning_sparse_remainder {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (F : Finset (Finset V)) (t : ℕ) (ht : 0 < t)
    (D p : ℝ) (hD : 0 < D) (hp : 0 < p) (hp1 : p ≤ 1)
    (hdeg : (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) ≤ D * W.card)
    (hF : ∀ X ∈ F, X ⊆ W ∧ X.card = t)
    (hfew : p^t * F.card ≤ p * W.card / 4) :
    ∃ U ⊆ W, p * W.card / 2 ≤ U.card ∧
        (∀ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ 4 * p * D) ∧
        ∀ C ∈ F, ¬ C ⊆ U := by
  classical
  let b := 1 / (4*p*D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hcost : b * p^2 * (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) ≤
      p * W.card / 4 := calc
    _ ≤ b * p^2 * (D * W.card) := mul_le_mul_of_nonneg_left hdeg (by positivity)
    _ = _ := by dsimp [b]; field_simp [hp.ne', hD.ne'] <;> ring
  obtain ⟨S, hSW, hs⟩ := thinning_graph_sample G W F t p b hp.le hp1 hF
  obtain ⟨R, hRS, hr, hrd⟩ := thinning_prune G S b hb.le
  obtain ⟨U, hUR, hu, hfree⟩ := thinning_delete_sets R F (fun C hC =>
    Finset.card_pos.mp (by rw [(hF C hC).2]; exact ht))
  have hcnt : (F.filter (· ⊆ R)).card ≤ (F.filter (· ⊆ S)).card :=
    Finset.card_le_card fun C hC => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hC).1, fun _ hx => hRS ((Finset.mem_filter.mp hC).2 hx)⟩
  have hsize : (R.card : ℝ) ≤ U.card + ((F.filter (· ⊆ S)).card : ℝ) := by
    exact_mod_cast (show R.card ≤ U.card + (F.filter (· ⊆ S)).card by omega)
  refine ⟨U, fun _ hx => hSW (hRS (hUR hx)), by linarith only [hs, hr, hsize, hfew, hcost],
    ?_, hfree⟩
  intro v hv
  have hc : (U.filter (G.Adj v)).card ≤ (R.filter (G.Adj v)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr
      ⟨hUR (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hbd : b * (4*p*D) = 1 := by dsimp [b]; field_simp
  have hle : b * ((U.filter (G.Adj v)).card : ℝ) ≤ b * (4*p*D) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb.le).trans
      ((hrd v (hUR hv)).trans_eq hbd.symm)
  by_contra! hbad
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hbad hb)

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩
```
