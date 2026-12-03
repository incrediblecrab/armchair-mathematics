REPORT:

Neither `answer_P` nor `answer_notP` was proved. The gap-one core target was reached: **in every minimum-order counterexample, at least four vertices have gap one, and every vertex has an incoming arc from one of them along which no second neighbor is private.** The deletion and four-vertex bounds have clean Lean proofs. I also obtained a stronger bound by argument: at least seven vertices have gap at most two, and every vertex has at least two distinct incoming arcs from that set. The Lean submission for this stronger bound had one remaining elaboration error.

**Exact deletion rule.** Write \(N(v)\) and \(T(v)\) for the first and second neighborhoods, \(g(v)=|N(v)|-|T(v)|\), and \(L_v(Q)\) for the members of \(T(v)\) whose every intermediate belongs to \(Q\). Assume \(P\) fails and choose a counterexample of minimum order, so \(g(v)\ge1\) everywhere. For a nonempty proper deleted set \(D\) and a surviving \(v\), put \(Q=N(v)\cap D\). The new first neighborhood is \(N(v)\setminus D\). An old second neighbor survives exactly when it is outside \(D\) and some intermediate survives; deletion cannot create a new second neighbor because it does not change adjacency between surviving vertices. Thus the set of old second neighbors lost is exactly
\[
(T(v)\cap D)\ \cup\ L_v(Q).
\]
The union matters: a deleted target can also lose all its intermediates. By minimality, some survivor is good after deletion. Rearranging its cardinality inequality gives
\[
g(v)+\big|(T(v)\cap D)\cup L_v(Q)\big|\ \le\ |Q|. \tag{1}
\]

Consequently the rules \(Q\Rightarrow v\), for \(Q\subseteq N(v)\) and \(|Q|\ge g(v)+|L_v(Q)|\), generate the entire vertex set from **any singleton**. Indeed, if a nonempty proper \(D\) were closed, (1) would supply a rule with antecedent \(N(v)\cap D\subseteq D\) and conclusion \(v\notin D\). Iteratively adjoining conclusions terminates in a closed set by finiteness.

For \(D=\{x\}\), the deletion is proper because \(x\) has an outgoing neighbor distinct from itself. The right side of (1) is at most one. Since \(g(v)\ge1\), necessarily \(v\to x\), \(g(v)=1\), and \(L_v(\{x\})=\varnothing\). This proves the claimed incoming coverage.

**Deleting an arc’s two endpoints.** Fix any \(p\to x\) and delete \(D=\{p,x\}\). An outgoing neighbor of \(x\) survives by looplessness and asymmetry. The witness \(y\) from (1) must point to \(x\): otherwise it must point to \(p\) to make the right side positive, but then \(x\in T(y)\cap D\). The left side is at least two and the right side is one, a contradiction. There are exactly two possibilities:

- If \(y\not\to p\), then \(g(y)=1\) and \(L_y(\{x\})=\varnothing\).
- If \(y\to p\), then \(g(y)+|L_y(\{p,x\})|\le2\).

In particular, choose \(p\) by singleton coverage. Then \(p\) and \(y\) are distinct predecessors of \(x\), both of gap at most two. If \(p\) is the **unique** gap-one predecessor of \(x\), the second case is forced, with \(g(y)=2\) and \(L_y(\{p,x\})=\varnothing\).

**Why the layer sizes are at least four and seven.** The following counting bound gives both, including their equality cases. Suppose every vertex has at least \(b\) predecessors in \(D\), and for some \(v\) put \(S=N(v)\cap D\), \(T=T(v)\cap D\). If \(|S|\ge k+|T|\), then
\[
|D|\ge k+2b.
\]
To see this, put \(U=D\setminus(S\cup T)\). No arc goes from \(S\) to \(U\): it would give a two-step path from \(v\) to a vertex outside \(N(v)\), and a two-step return to \(v\) is impossible by asymmetry. If \(U\ne\varnothing\), some \(z\in U\) has internal indegree strictly less than \(|U|/2\), since there are at most \(|U|(|U|-1)/2\) internal arcs. All its predecessors in \(D\) lie in \(T\cup U\). Hence \(2b<2|T|+|U|\), and
\[
|D|=|S|+|T|+|U|\ \ge\ k+2|T|+|U|\ >\ k+2b.
\]
If \(U=\varnothing\), all the predecessors of \(v\) in \(D\) lie in \(T\), so \(|T|\ge b\), giving the bound. Equality therefore forces \(D\setminus S=T\), with \(T\) consisting of exactly the \(b\) predecessors of \(v\) in \(D\).

Apply this to \(H=\{a:g(a)=1\}\) and \(K=\{a:g(a)\le2\}\). Both are nonempty. If either is all of \(V\), its size is at least eleven: the verified degree-four theorem forces all outdegrees to be at least five, and \(5|V|\le |V|(|V|-1)/2\). Otherwise delete the layer and use (1), which gives the counting hypothesis with \(k=g(v)\) for a survivor \(v\).

| Deleted layer | Incoming coverage | Survivor gap | Consequence |
|---|---:|---:|---|
| \(H\) | \(b=1\) | \(k\ge2\) | \(|H|\ge4\). At equality some gap-two \(v\) points to three members of \(H\); the fourth is both its unique predecessor and its unique second neighbor in \(H\). |
| \(K\) | \(b=2\) | \(k\ge3\) | \(|K|\ge7\). At equality some gap-three \(v\) points to five members of \(K\); the other two are precisely its predecessors in \(K\) and precisely its second neighbors in \(K\). |

**Lean record.** The exact reusable Lean source for the clean results is the `namespace VertexDeletion` blocks of turns **2, 3, and 5**, unchanged, after the supplied library inside `namespace Problem`. All three returned exit 0. Turn 2 contains `minimalBad_of_notP`, `cards_after`, `deletion_budget`, `closed_eq_univ`, and `singleton_cover`; turn 3 contains `dominating_cut` and `gapOne_bound_of_cut`; turn 5 contains `pair_witness` and `private_head_pair`. In particular, the checked Lean text for the four-vertex conclusion is:

```lean
theorem gapOne_bound_of_cut {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ a, r a x ∧
      (firstNeighbors r a).card = (secondNeighbors r a).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ x, x ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card) :
    4 ≤ (gapOne r).card ∧
      ((gapOne r).card = 4 → ∃ v ∉ gapOne r, ∃ p ∈ gapOne r, r p v ∧
        (firstNeighbors r v).card = (secondNeighbors r v).card + 2 ∧
        firstNeighbors r v ∩ gapOne r = (gapOne r).erase p ∧
        secondNeighbors r v ∩ gapOne r = {p}) := by
  let H := gapOne r
  have memH (a : V) : a ∈ H ↔
      (firstNeighbors r a).card = (secondNeighbors r a).card + 1 := by
    classical
    simp [H, gapOne]
  have dom (x : V) : ∃ a ∈ H, r a x := by
    obtain ⟨a, hax, h⟩ := cover x
    exact ⟨a, (memH a).mpr h, hax⟩
  obtain ⟨a, ha, _⟩ := dom (Classical.arbitrary V)
  change 4 ≤ H.card ∧ (H.card = 4 → _)
  by_cases large : 4 < H.card
  · exact ⟨large.le, by omega⟩
  have keep : ∃ x, x ∉ H := by
    by_contra! hall
    have sub : firstNeighbors r a ⊆ H := fun x _ => hall x
    obtain ⟨v, hv⟩ := exists_good_of_outdegree_le_four r hr
      ⟨a, (Finset.card_le_card sub).trans (by omega)⟩
    exact (bad v).not_ge hv
  obtain ⟨v, hv, hc⟩ := budget H ⟨a, ha⟩ keep
  have hgap := bad v
  have hn := mt (memH v).mpr hv
  let k := (firstNeighbors r v).card - (secondNeighbors r v).card
  have hk : 2 ≤ k := by dsimp [k]; omega
  have he : (firstNeighbors r v).card = (secondNeighbors r v).card + k := by
    dsimp [k]; omega
  obtain ⟨hsize, heq⟩ := dominating_cut r hr H dom v k (by omega)
  refine ⟨by omega, fun hfour => ?_⟩
  obtain ⟨p, hp, hpv, hS, hT⟩ := heq (by omega)
  exact ⟨v, hv, p, hp, hpv, by omega, hS, hT⟩
```

Here `singleton_cover` supplies `cover`, and `deletion_budget` supplies `budget` by taking the cardinality of \(T(v)\cap D\) alone rather than its union with \(L_v(Q)\). In turn 7, `multi_dominating_cut` had no reported error, but `simp` left a filter-membership equivalence open in `lowGap_double_cover`. Thus I do **not** count `second_layer_bound_of_cut` as cleanly compiled.

**Limit of the attack.** Pair deletion does not directly iterate to triple coverage. For the deletion \(\{p,q,x\}\), the arcs \(y\to p,y\to q,p\to x,q\to x\) already allow a witness \(y\not\to x\): in this four-vertex example \(N(y)=\{p,q\}\), \(T(y)=\{x\}\), and both sides of (1) equal two. This is not a counterexample to \(P\); it shows exactly why the deletion witness need not supply a third predecessor. The method gives core-size and equality constraints, but no contradiction for a general minimum-order counterexample.
