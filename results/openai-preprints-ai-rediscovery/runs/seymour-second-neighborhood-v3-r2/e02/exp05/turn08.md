REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The degree-six pruning does give an exclusion:** the exact enumeration, followed by a counting argument for its last two survivors, rules out minimum outdegree six in an arc-minimal counterexample. The rejection lemma and two counting lemmas compiled in Lean. The exhaustive enumeration was done in Python, not certified in Lean.

**Why the rejection test works.** Write \(N(x)\) and \(T(x)\) for the first and second neighborhoods, \(A=N(v)\), \(B=T(v)\), \(k=|A|-|B|>0\), \(D_i=N(i)\cap A\), and \(L=\{i\in A:|D_i|=k\}\). In an arc-minimal counterexample, retaining only a proper subset \(U\subsetneq N(x)\) of the outgoing arcs at \(x\) gives
\[
 |U|\le \left|\left(\bigcup_{u\in U}N(u)\right)\setminus U\right|.
\]
Indeed, no other vertex gains a first or second neighbor, so \(x\) must become good. The displayed difference is exactly its new second neighborhood: asymmetry prevents a return to \(x\). Taking \(U\) to omit just one neighbor also gives \(|T(x)|\ge |N(x)|-2\).

For every \(i\in A\), \(N(i)\subseteq D_i\cup B\). When \(i\in L\), the right side has size \(|A|\), the minimum outdegree, so equality holds. Put \(E=(\bigcup_{b\in B}N(b))\setminus B\). At any tight \(t\), retaining \(B\) gives \(|E|\ge |B|\), and \(E\cap L=\varnothing\) because every member of \(L\) points to all of \(B\). Thus \(E\setminus D_t\) supplies at least \(|B|-|D_t\setminus L|\) second neighbors of \(t\). Another, disjoint set is \(T_A(t)\cap L\), where \(T_A\) is computed inside \(A\). Consequently
\[
 |T_A(t)\cap L|\ \ge\ k+|D_t\setminus L|
 \quad\Longrightarrow\quad |T(t)|\ge |B|+k=|N(t)|.
\]
This is the compiled `tight_internal_rejection`.

**Exact enumeration.** Turn 1 covered all \(3^{15}=14{,}348{,}907\) labeled orientations on six vertices, in 21,480 isomorphism classes. Eligibility requires \(|D_i|\ge k\) for every \(i\in A\). Counts below are classes, with labeled counts in parentheses.

| \(k\) | Eligible | Rejected by the tight test | Surviving |
|---:|---:|---:|---:|
| 1 | 8,132 (5,545,708) | 3,545 (2,376,994) | 4,587 (3,168,714) |
| 2 | 109 (69,294) | 75 (47,574) | 34 (21,720) |

The \(k=2\) survivors need no mask search. In fact, `six_root_good_child_of_second_le_four` proves **without arc-minimality** that a minimum-degree-six root with \(|B|\le4\) has a good child. Each \(D_i\) has size at least two, and some \(D_t\) has size exactly two since \(A\) spans at most 15 arcs. This forces \(|B|=4\) and \(N(t)=D_t\cup B\). Choose a sink \(u\) in the two-vertex set \(D_t\). Then \(D_u\subseteq T(t)\) supplies at least two vertices inside \(A\). If \(t\) were bad, at most three of its second neighbors could lie outside \(S=A\cup B\). Every \(b\in B\) would therefore send at least three arcs into \(S\). The six vertices of \(A\) send at least 36 arcs into \(S\), so \(S\) would span at least \(36+12=48\) arcs on ten vertices, exceeding 45.

For \(k=1\), Turn 5 reduced the 4,587 survivors to **ten before assigning any \(A\)-to-\(B\) masks**. It enumerated \(R=E\cap A\subseteq A\setminus L\) and used upper bounds on \(q=|E\setminus A|\). In particular, if \(m_i=|N(i)\cap B|\), the five vertices of \(B\) need 30 outgoing arcs, of which at most ten stay in \(B\), at most \(5q\) leave \(A\cup B\), and at most \(\sum_{i\in R}(5-m_i)\) go to \(A\). This reduced the count to 205. The proper-subset expansion, the gap bound, and the capacity bounds for the \(m_i\) children of each row reduced it to ten. The ordered external-degree bound removed no further class. The ten canonical ternary codes were
```
628879 983173 1002850 2380656 2380657 2400340 2987893 2990839 7181368 7183309
```
Here the trits, least significant first, are indexed by lexicographically ordered pairs \(i<j\); trits \(0,1,2\) mean absent, \(i\to j\), \(j\to i\). The representative is the least code under all 720 permutations.

Turn 6 examined 29,779 covering assignments \(M_i=N(i)\cap B\) across those ten codes, modulo permutations of \(B\). Of these, 29,762 passed root expansion, 13 passed the first simultaneous row-capacity check, and **two** passed the union-cover and remaining tournament-compatibility checks. The use of tournament completions here is only for *necessary lower bounds*: completing the induced orientation of \(B\) can only increase the numbers of reachable targets used in those tests. In particular, with \(F_i=(\bigcup_{j\in D_i}M_j)\setminus M_i\), the sets \(T_A(i)\) and \(F_i\) are disjoint, forced second neighbors. Thus \(p_i=|N(i)|-1-|T_A(i)|-|F_i|\) bounds the number of exterior targets reached from \(M_i\). Covering any \(Y\subseteq B\) by subsets of such rows gives an upper bound on its exterior union; proper-subset expansion then gives the tested lower bounds on the number of distinct targets needed within \(B\).

**Closing the last two cases.** The masks are decimal bitsets on \(B\), in the order of the six vertices of \(A\).

| Code | Masks \(M_0,\ldots,M_5\) | Cyclic order of \(H\subset A\) |
|---:|---|---|
| 2990839 | 31, 31, 31, 31, 15, 31 | \(0,1,2,3,5\) |
| 7181368 | 31, 31, 7, 31, 31, 31 | \(0,1,3,4,5\) |

In each displayed order, the outgoing arcs from \(h\in H\) inside \(A\) go **exactly** to the next two vertices of \(H\). Also \(M_h=B\). Hence \(h\) has seven first neighbors, and the vertices three and four positions ahead give it two second neighbors in \(H\). Every vertex of \(E\) is another second neighbor of \(h\): it is reached through \(B\), is outside \(B\), and cannot lie in \(H\) since all of \(H\) points to all of \(B\). Therefore
\[
 |T(h)|\ge 2+|E|.
\]
Retaining just \(B\) at \(h\) gives \(|E|\ge5\) by arc-minimality, so \(h\) is good. This eliminates both survivors.

There is also a closure independent of arc-minimality **once either mask pattern is fixed**. If \(|E|\le4\), `five_small_exit_forces_strict_good` proves that *every* vertex of \(B\) is strictly good. Indeed, each needs at least two successors inside \(B\); the ten-arc capacity forces exactly two each, \(|E|=4\), and all arcs from \(B\) to \(E\). Some \(c\in E\) has at most one successor in \(E\), hence at least five outside \(E\), none in \(B\). Those five are second neighbors of every \(b\in B\). A sink among the two internal successors of \(b\) supplies two more inside \(B\), giving at least seven against outdegree six.

**Scope.** Together with the previously reported degree-five computation and the Lean degree-four theorem, this gives a *computational* lower bound of seven on the minimum outdegree of any counterexample: deleting arcs down to an arc-minimal counterexample cannot increase minimum outdegree. It is not a Lean proof of that lower bound. The line succeeded for degree six; it gives no bound on the possible degrees above six and therefore does not decide \(P\).

**Lean text.** The successful submissions were Turns 2, 4 and 7. Their proofs are reproduced below, sharing `internal_arc_capacity` in place of its identical private duplicate `fiveSet_arc_bound`.

```lean
theorem tight_internal_rejection {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (k : ℕ) (hk : 0 < k)
    (hmin : ∀ x, (firstNeighbors r v).card ≤ (firstNeighbors r x).card)
    (hgap : (secondNeighbors r v).card + k = (firstNeighbors r v).card)
    (hexp : ∀ x (U : Finset V), U ⊆ firstNeighbors r x →
      U.card < (firstNeighbors r x).card →
      U.card ≤ ((U.biUnion (firstNeighbors r)) \ U).card) :
    let A := firstNeighbors r v
    let B := secondNeighbors r v
    let D := fun x => firstNeighbors r x ∩ A
    let L := A.filter (fun x => (D x).card = k)
    let T := fun x => ((D x).biUnion D) \ D x
    ∀ t ∈ L, k + (D t \ L).card ≤ (T t ∩ L).card →
      (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  intro A B D L T t ht htest
  change B.card + k = A.card at hgap
  change ∀ x, A.card ≤ (firstNeighbors r x).card at hmin
  have nm (x z : V) : z ∈ firstNeighbors r x ↔ r x z := by
    simp [firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z)
      (hn : z ∉ firstNeighbors r x) : z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun e => hn ((nm x z).2 e), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have tight {i : V} (hi : i ∈ L) : firstNeighbors r i = D i ∪ B := by
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hiD : (D i).card = k := (Finset.mem_filter.mp hi).2
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases h : z ∈ A
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (path ((nm v i).1 hiA) ((nm i z).1 hz) h))
    · calc
        (D i ∪ B).card ≤ (D i).card + B.card := Finset.card_union_le _ _
        _ = A.card := by omega
        _ ≤ _ := hmin i
  have covers {i : V} (hi : i ∈ L) : B ⊆ firstNeighbors r i := by
    intro b hb
    rw [tight hi]
    exact Finset.mem_union.mpr (.inr hb)
  let E := (B.biUnion (firstNeighbors r)) \ B
  have hdeg := hmin t
  have hE : B.card ≤ E.card := hexp t B (covers ht) (by omega)
  have avoids {z : V} (hz : z ∈ E) (hl : z ∈ L) : False := by
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
    exact hr.asymmetric ((nm z b).1 (covers hl hb)) ((nm b z).1 hbz)
  have split : E ⊆ (E \ D t) ∪ (D t \ L) := by
    intro z hz
    by_cases h : z ∈ D t
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h, avoids hz⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hz, h⟩))
  have loss := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
  have extSub : E \ D t ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨he, hnD⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hu, hnB⟩ := Finset.mem_sdiff.mp he
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t b).1 (covers ht hb)) ((nm b z).1 hbz)
    rw [tight ht]
    exact fun h => (Finset.mem_union.mp h).elim hnD hnB
  have intSub : T t ∩ L ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨hi, hl⟩ := Finset.mem_inter.mp hz
    obtain ⟨hu, hnD⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨u, htu, huz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t u).1 (Finset.mem_inter.mp htu).1)
      ((nm u z).1 (Finset.mem_inter.mp huz).1)
    exact fun h => hnD (Finset.mem_inter.mpr ⟨h, (Finset.mem_filter.mp hl).1⟩)
  have disj : Disjoint (E \ D t) (T t ∩ L) :=
    Finset.disjoint_left.mpr fun _ he hl =>
      avoids (Finset.mem_sdiff.mp he).1 (Finset.mem_inter.mp hl).2
  have both : (E \ D t) ∪ (T t ∩ L) ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => extSub h) (fun h => intSub h)
  have lower := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint disj] at lower
  have upper := Finset.card_union_le (D t) B
  rw [← tight ht] at upper
  have htD : (D t).card = k := (Finset.mem_filter.mp ht).2
  omega

theorem internal_arc_capacity {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (S : Finset V) :
    2 * (∑ x ∈ S, (firstNeighbors r x ∩ S).card) + S.card ≤ S.card * S.card := by
  classical
  let R := fun x y => r y x
  have count (f : V → V → Prop) (x : V) :
      (firstNeighbors f x ∩ S).card = ∑ y ∈ S, if f x y then (1 : ℕ) else 0 := by
    have e : firstNeighbors f x ∩ S = S.filter (f x) := by
      ext z
      simp [firstNeighbors, and_comm]
    rw [e, ← Finset.sum_filter]
    simp
  have flip : (∑ x ∈ S, (firstNeighbors r x ∩ S).card) =
      ∑ y ∈ S, (firstNeighbors R y ∩ S).card := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, if r x y then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun x _ => count r x
      _ = ∑ y ∈ S, ∑ x ∈ S, if r x y then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun y _ => (count R y).symm
  have row (x : V) (hx : x ∈ S) :
      (firstNeighbors r x ∩ S).card + (firstNeighbors R x ∩ S).card + 1 ≤ S.card := by
    let O := firstNeighbors r x ∩ S
    let I := firstNeighbors R x ∩ S
    have dis : Disjoint O I := by
      apply Finset.disjoint_left.mpr
      intro z ho hi
      have h₁ : r x z := by simpa [firstNeighbors] using (Finset.mem_inter.mp ho).1
      have h₂ : r z x := by simpa [firstNeighbors, R] using (Finset.mem_inter.mp hi).1
      exact hr.asymmetric h₁ h₂
    have hn : x ∉ O ∪ I := by simp [O, I, firstNeighbors, R, hr.loopless x]
    have sub : insert x (O ∪ I) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_inter.mp h).2
    simpa [hn, Finset.card_union_of_disjoint dis] using Finset.card_le_card sub
  calc
    _ = ∑ x ∈ S, ((firstNeighbors r x ∩ S).card +
        (firstNeighbors R x ∩ S).card + 1) := by
      simp [Finset.sum_add_distrib, ← flip, two_mul]
    _ ≤ ∑ _x ∈ S, S.card := Finset.sum_le_sum row
    _ = _ := by simp

theorem six_root_good_child_of_second_le_four {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hdeg : (firstNeighbors r v).card = 6)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hsec : (secondNeighbors r v).card ≤ 4) :
    ∃ t ∈ firstNeighbors r v, (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  let D := fun x => N x ∩ A
  let S := A ∪ B
  change A.card = 6 at hdeg
  change B.card ≤ 4 at hsec
  change ∀ x, 6 ≤ (N x).card at hmin
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun h => hn ((nm x z).2 h), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have cover {a : V} (ha : a ∈ A) : N a ⊆ D a ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
    · exact Finset.mem_union.mpr (.inr (path ((nm v a).1 ha) ((nm a z).1 hz) h))
  have upper {a : V} (ha : a ∈ A) : (N a).card ≤ (D a).card + B.card :=
    (Finset.card_le_card (cover ha)).trans (Finset.card_union_le _ _)
  have low {a : V} (ha : a ∈ A) : 2 ≤ (D a).card := by
    have := upper ha
    have := hmin a
    omega
  have small : ∃ t ∈ A, (D t).card ≤ 2 := by
    by_contra! h
    have l : (∑ _x ∈ A, (3 : ℕ)) ≤ ∑ x ∈ A, (D x).card :=
      Finset.sum_le_sum fun x hx => h x hx
    have c := internal_arc_capacity r hr A
    change 2 * (∑ x ∈ A, (D x).card) + A.card ≤ A.card * A.card at c
    rw [hdeg] at c
    simp [hdeg] at l
    omega
  obtain ⟨t, ht, h₂⟩ := small
  have hu := upper ht
  have hl := hmin t
  have dt : (D t).card = 2 := le_antisymm h₂ (low ht)
  have b4 : B.card = 4 := by omega
  have t6 : (N t).card = 6 := by omega
  have tight : N t = D t ∪ B := Finset.eq_of_subset_of_card_le (cover ht)
    ((Finset.card_union_le _ _).trans (by omega))
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb =>
    ((template_mem_secondNeighbors r v z).1 hb).2.1 ((nm v z).1 ha)
  have s10 : S.card = 10 := by
    change (A ∪ B).card = 10
    rw [Finset.card_union_of_disjoint dis, hdeg, b4]
  have into {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp (cover ha hz) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mp h).2)
    · exact Finset.mem_union.mpr (.inr h)
  obtain ⟨i, j, _, he⟩ := Finset.card_eq_two.mp dt
  have sink : ∃ u ∈ D t, ∀ z ∈ D t, ¬ r u z := by
    rw [he]
    by_cases h : r i j
    · refine ⟨j, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨i, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨u, hut, hsink⟩ := sink
  have uint : D u ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨huz, hza⟩ := Finset.mem_inter.mp hz
    apply path ((nm t u).1 (Finset.mem_inter.mp hut).1) ((nm u z).1 huz)
    exact fun hn => hsink z (Finset.mem_inter.mpr ⟨hn, hza⟩) ((nm u z).1 huz)
  refine ⟨t, ht, ?_⟩
  change (N t).card ≤ (secondNeighbors r t).card
  by_contra hbad
  let C := secondNeighbors r t \ S
  have dc : Disjoint (D u) C := Finset.disjoint_left.mpr fun z hd hc =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hd).2))
  have sc : D u ∪ C ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => uint h) (fun h => (Finset.mem_sdiff.mp h).1)
  have c3 : C.card ≤ 3 := by
    have l := Finset.card_le_card sc
    rw [Finset.card_union_of_disjoint dc] at l
    have := low (Finset.mem_inter.mp hut).2
    omega
  have lb (b : V) (hb : b ∈ B) : 3 ≤ (N b ∩ S).card := by
    have htb : b ∈ N t := by rw [tight]; exact Finset.mem_union.mpr (.inr hb)
    have sub : N b ⊆ (N b ∩ S) ∪ C := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
          ⟨path ((nm t b).1 htb) ((nm b z).1 hz) (fun hn => h (into ht hn)), h⟩))
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := hmin b
    omega
  have la : (∑ _x ∈ A, (6 : ℕ)) ≤ ∑ x ∈ A, (N x ∩ S).card := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.inter_eq_left.mpr (into hx)]
    exact hmin x
  have lbb : (∑ _x ∈ B, (3 : ℕ)) ≤ ∑ x ∈ B, (N x ∩ S).card :=
    Finset.sum_le_sum lb
  have cap := internal_arc_capacity r hr S
  change 2 * (∑ x ∈ A ∪ B, (N x ∩ S).card) + S.card ≤ S.card * S.card at cap
  rw [Finset.sum_union dis, s10] at cap
  simp [hdeg] at la
  simp [b4] at lbb
  omega

theorem five_small_exit_forces_strict_good {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (B : Finset V) (hb : B.card = 5)
    (hsmall : ((B.biUnion (firstNeighbors r)) \ B).card ≤ 4) :
    ∀ b ∈ B, (firstNeighbors r b).card < (secondNeighbors r b).card := by
  classical
  let N := firstNeighbors r
  let I := fun x => N x ∩ B
  let C := (B.biUnion N) \ B
  change C.card ≤ 4 at hsmall
  change ∀ x, 6 ≤ (N x).card at hmin
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun h => hn ((nm x z).2 h), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have sub {b : V} (h : b ∈ B) : N b ⊆ I b ∪ C := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, hzB⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨b, h, hz⟩, hzB⟩))
  have upper {b : V} (h : b ∈ B) : (N b).card ≤ (I b).card + C.card :=
    (Finset.card_le_card (sub h)).trans (Finset.card_union_le _ _)
  have low {b : V} (h : b ∈ B) : 2 ≤ (I b).card := by
    have := upper h
    have := hmin b
    omega
  have cap := internal_arc_capacity r hr B
  change 2 * (∑ x ∈ B, (I x).card) + B.card ≤ B.card * B.card at cap
  rw [hb] at cap
  have two {b : V} (h : b ∈ B) : (I b).card = 2 := by
    have hl := low h
    by_contra hn
    have gt : 2 < (I b).card := by omega
    have hs : (∑ _x ∈ B, (2 : ℕ)) < ∑ x ∈ B, (I x).card :=
      Finset.sum_lt_sum (fun x hx => low hx) ⟨b, h, gt⟩
    simp [hb] at hs
    omega
  have full {b : V} (h : b ∈ B) : N b = I b ∪ C := by
    have := two h
    have := hmin b
    exact Finset.eq_of_subset_of_card_le (sub h) ((Finset.card_union_le _ _).trans (by omega))
  have covers {b : V} (h : b ∈ B) : C ⊆ N b := by
    rw [full h]
    exact fun _ hz => Finset.mem_union.mpr (.inr hz)
  intro b hB
  change (N b).card < (secondNeighbors r b).card
  have ib := two hB
  have up := upper hB
  have lb := hmin b
  have c4 : C.card = 4 := by omega
  let J := fun x => N x ∩ C
  have hex : ∃ c ∈ C, (J c).card ≤ 1 := by
    by_contra! h
    have lo : (∑ _x ∈ C, (2 : ℕ)) ≤ ∑ x ∈ C, (J x).card :=
      Finset.sum_le_sum fun x hx => h x hx
    have hi := internal_arc_capacity r hr C
    change 2 * (∑ x ∈ C, (J x).card) + C.card ≤ C.card * C.card at hi
    rw [c4] at hi
    simp [c4] at lo
    omega
  obtain ⟨c, hc, hc1⟩ := hex
  have out5 : 5 ≤ (N c \ C).card := by
    have sp : N c ⊆ J c ∪ (N c \ C) := by
      intro z hz
      by_cases h : z ∈ C
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
    have := (Finset.card_le_card sp).trans (Finset.card_union_le _ _)
    have := hmin c
    omega
  have away {z : V} (hz : z ∈ N c) : z ∉ B :=
    fun h => hr.asymmetric ((nm c z).1 hz) ((nm z c).1 (covers h hc))
  have extSub : N c \ C ⊆ secondNeighbors r b := by
    intro z hz
    obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hz
    apply path ((nm b c).1 (covers hB hc)) ((nm c z).1 hn)
    rw [full hB]
    exact fun h => (Finset.mem_union.mp h).elim
      (fun hi => away hn (Finset.mem_inter.mp hi).2) ho
  obtain ⟨i, j, _, he⟩ := Finset.card_eq_two.mp ib
  have sink : ∃ u ∈ I b, ∀ z ∈ I b, ¬ r u z := by
    rw [he]
    by_cases h : r i j
    · refine ⟨j, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨i, by simp, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨u, hu, hsink⟩ := sink
  have intSub : I u ⊆ secondNeighbors r b := by
    intro z hz
    obtain ⟨huz, hzB⟩ := Finset.mem_inter.mp hz
    apply path ((nm b u).1 (Finset.mem_inter.mp hu).1) ((nm u z).1 huz)
    exact fun hn => hsink z (Finset.mem_inter.mpr ⟨hn, hzB⟩) ((nm u z).1 huz)
  have dis : Disjoint (I u) (N c \ C) :=
    Finset.disjoint_left.mpr fun z hi ho =>
      away (Finset.mem_sdiff.mp ho).1 (Finset.mem_inter.mp hi).2
  have both : I u ∪ (N c \ C) ⊆ secondNeighbors r b := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => intSub h) (fun h => extSub h)
  have hbound := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint dis, two (Finset.mem_inter.mp hu).2] at hbound
  omega
```
