REPORT:

Neither `answer_P` nor `answer_notP` was proved. The proposed flow is sufficient, and there is a strictly stronger, **necessary and sufficient** test for a fixed weight vector on a ball to certify every completion. Both results compiled in Lean. There is also a limitation: even at arbitrarily large minimum outdegree, every root of a graph can fail the stronger test although every vertex is good.

**The exact completion test.** Write \(A=N_1^+(v)\), \(B=N_2^+(v)\), \(K=\{v\}\cup A\cup B\), and \(y(X)=\sum_{i\in X}y_i\). For \(D\subseteq B\), let \(N^-_K(D)\) be the vertices of \(K\) pointing to at least one member of \(D\). A nonzero integer vector \(y\ge0\) on \(K\), extended by zero, certifies every completion of the ball if and only if both conditions hold:

1. Every column of the induced ball satisfies the certificate inequality, counting only two-step paths internal to \(K\).
2. For every \(D\subseteq B\), \(y(D)\le y(N^-_K(D)\setminus D)\).

Indeed, no vertex in \(\{v\}\cup A\) can point outside \(K\). For an exterior target \(z\), let \(D\) be its in-neighbors in \(K\). Its first-neighbor contribution is exactly \(y(D)\). Each \(i\in N^-_K(D)\setminus D\) reaches \(z\) in two steps but not in one, giving the required second-neighbor contribution. For an interior target, completion preserves every internal witness. Conversely, adjoining an isolated vertex tests the interior columns without adding witnesses. For each \(D\), adjoining a single sink whose in-neighbors are exactly \(D\) tests the exterior inequality with equality in the description of its two neighborhoods. Thus none of the inequalities can be dropped merely on the grounds that its exterior target might be unrealizable.

The proposed flow implies condition 2: sum its column lower bounds over \(D\), exchange sums, and apply the row capacities only to vertices of \(A\) pointing into \(D\). The stronger test also has a polynomial-size flow formulation. Rewrite its cut as
\[
2y(D)\le y(D\cup N^-_K(D)).
\]
Give each \(b\in B\) exactly \(2y_b\) demand slots and each \(i\in K\) exactly \(y_i\) supply slots. A demand at \(b\) may use a slot at \(i=b\) or \(i\to b\). Weighted Hall says precisely that all demands can be matched to distinct supplies. Rational weights and flows can be cleared to integers. With nonzero \(y\), the verified library’s double-counting theorem then excludes a counterexample completion.

**Strict separation, with exact witnesses.** On vertices \(0,\ldots,5\), take root \(0\) and outlists
\[
(123,\;235,\;45,\;24,\;1,\;034).
\]
Here \(A=\{1,2,3\}\), \(B=\{4,5\}\). For \(y=(0,3,1,1,3,1)\), the six interior column gaps (first minus second) are \((-3,0,0,0,0,0)\). For \(D=\{4\},\{5\},\{4,5\}\), the demand/available-supply pairs in condition 2 are \((3,3),(1,4),(4,5)\); the empty cut is automatic. This ball therefore excludes every counterexample completion.

The original flow fails here **for every nonzero \(y\)**, not just for this witness. Let \(L_j(y)\) denote interior column gap \(j\). The original flow requires \(y_4-y_2-y_3\le0\), since only \(2,3\) can supply \(4\) from \(A\). Direct multiplication gives
\[
16L_1+11L_2+5L_3+23L_4+8L_5+9(y_4-y_2-y_3)=\sum_{i=0}^5y_i.
\]
Every term on the left must be nonpositive, contradicting nonzero mass. The stronger test succeeds because vertex \(5\) can cover an exterior target reached from \(4\) when \(5\) does not itself point to that target.

**Where the line fails.** Take a directed four-cycle and replace each vertex by an independent set of size \(d\ge1\), with all arcs from each set to the next. Every vertex has exactly \(d\) first and \(d\) second neighbors. At *every* root \(v\), however, the induced ball has just the arcs \(v\to A\to B\). An interior column at any \(a\in A\) forces \(y_v\le0\). A column at any \(b\in B\) then forces \(y(A)\le y_v=0\). Finally the exterior cut \(D=B\) forces \(y(B)\le y(A)=0\). No nonzero certificate passes even the exact test. Thus looking for some root admitting a completion-independent certificate cannot by itself prove \(P\) on all graphs. This is an obstruction to the method, not to \(P\).

On the research log’s degree-six example, the original LP was infeasible at \(v\) and feasible at representatives of all four other vertex classes, with the primal or dual witness checked in rational arithmetic. The exact test also fails at \(v\): in the log’s notation \(A=T\cup\{a\}\), its full-boundary cut is \(y(B)-y(A)\le0\). The identity
\[
3\sum_{t\in T}L_t+2\sum_{b\in B}L_b+5\bigl(y(B)-y(A)\bigr)
=5y_v+5y(T)+20y_a+5y(B)
\]
rules out nonzero mass. Adding arcs back to \(v\) from the first \(j\) cyclically consecutive vertices of \(B\) left the original LP infeasible for \(j=1,2,3,4\) and made it feasible for \(j=5\). The test remains useful for excluding individual balls; what is missing is a reason a hypothetical counterexample must contain an excludable ball.

**Lean text.** The following are the successful blocks from turns 1, 4, and 7, with the repeated definition of `flowCovered` included only once. The concrete separating example and the four-cycle obstruction above are exact arguments, not additional Lean theorems.

```lean
noncomputable def flowBall {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact insert v (firstNeighbors r v ∪ secondNeighbors r v)

def ballSecond {V : Type} (r : V → V → Prop) (K : Finset V) (i z : V) : Prop :=
  z ≠ i ∧ ¬ r i z ∧ ∃ j ∈ K, r i j ∧ r j z

open Classical in
theorem flowBall_zero_extension {V : Type} [Fintype V] (r : V → V → Prop) (v : V)
    (y : V → ℕ) (f : V → V → ℕ)
    (hlocal : ∀ z ∈ flowBall r v,
      (∑ i ∈ flowBall r v, if r i z then y i else 0) ≤
      ∑ i ∈ flowBall r v, if ballSecond r (flowBall r v) i z then y i else 0)
    (hrow : ∀ a ∈ firstNeighbors r v, (∑ b ∈ secondNeighbors r v, f a b) ≤ y a)
    (hcol : ∀ b ∈ secondNeighbors r v, y b ≤ ∑ a ∈ firstNeighbors r v, f a b)
    (hsupp : ∀ a ∈ firstNeighbors r v, ∀ b ∈ secondNeighbors r v, f a b ≠ 0 → r a b)
    (z : V) :
    (∑ i, if z ∈ firstNeighbors r i then (if i ∈ flowBall r v then y i else 0) else 0) ≤
    ∑ i, if z ∈ secondNeighbors r i then (if i ∈ flowBall r v then y i else 0) else 0 := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let K := flowBall r v
  have trunc (p : V → Prop) [DecidablePred p] :
      (∑ i, if p i then (if i ∈ K then y i else 0) else 0) =
      ∑ i ∈ K, if p i then y i else 0 := by
    have hk : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
    calc
      _ = ∑ i, if i ∈ K then (if p i then y i else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ K <;> simp [h]
      _ = _ := by rw [← Finset.sum_filter, hk]
  rw [trunc (fun i => z ∈ firstNeighbors r i), trunc (fun i => z ∈ secondNeighbors r i)]
  have first (i j : V) : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  simp only [first]
  by_cases hz : z ∈ K
  · refine (hlocal z hz).trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases h : ballSecond r K i z
    · obtain ⟨hne, hn, j, _, hij, hjz⟩ := h
      have h' := (template_mem_secondNeighbors r i z).2 ⟨hne, hn, j, hij, hjz⟩
      simp [show ballSecond r (flowBall r v) i z from ⟨hne, hn, j, by assumption, hij, hjz⟩, h']
    · simp [K] at h
      simp [h]
  · have incA : A ⊆ K := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl h))
    have incB : B ⊆ K := fun _ h => Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr h))
    have nzv : z ≠ v := by
      rintro rfl
      exact hz (Finset.mem_insert_self _ _)
    have nvz : ¬ r v z := fun e => hz (incA ((first v z).2 e))
    have nar {a : V} (ha : a ∈ A) : ¬ r a z := fun e =>
      hz (incB ((template_mem_secondNeighbors r v z).2 ⟨nzv, nvz, a, (first v a).1 ha, e⟩))
    calc
      _ = ∑ b ∈ B, if r b z then y b else 0 := by
        symm
        apply Finset.sum_subset incB
        intro i hi hn
        change i ∈ insert v (A ∪ B) at hi
        rcases Finset.mem_insert.mp hi with e | hi
        · subst i
          simp [nvz]
        · rcases Finset.mem_union.mp hi with ha | hb
          · simp [nar ha]
          · exact (hn hb).elim
      _ ≤ ∑ b ∈ B, ∑ a ∈ A, if r b z then f a b else 0 := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases h : r b z
        · simpa only [if_pos h] using hcol b hb
        · simp [h]
      _ = ∑ a ∈ A, ∑ b ∈ B, if r b z then f a b else 0 := Finset.sum_comm
      _ ≤ ∑ a ∈ A, if z ∈ secondNeighbors r a then y a else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases h : z ∈ secondNeighbors r a
        · rw [if_pos h]
          refine le_trans (Finset.sum_le_sum ?_) (hrow a ha)
          intro b _
          by_cases e : r b z <;> simp [e]
        · rw [if_neg h]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro b hb
          by_cases e : r b z
          · rw [if_pos e]
            by_contra hf
            apply h
            apply (template_mem_secondNeighbors r a z).2
            refine ⟨?_, nar ha, b, hsupp a ha b hb hf, e⟩
            rintro rfl
            exact hz (incA ha)
          · simp [e]
      _ ≤ ∑ i ∈ K, if z ∈ secondNeighbors r i then y i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg incA (by intros; exact Nat.zero_le _)

def flowCovered {V : Type} [Fintype V] (y : V → ℕ) (p q : V → Prop) : Prop := by
  classical
  exact (∑ i, if p i then y i else 0) ≤ ∑ i, if q i then y i else 0

private theorem flowCovered_weaken {V : Type} [Fintype V] {y : V → ℕ}
    {p q p' q' : V → Prop} (h : flowCovered y p q)
    (hp : ∀ i, p' i → p i) (hq : ∀ i, q i → q' i) : flowCovered y p' q' := by
  classical
  have mono {s t : V → Prop} (hst : ∀ i, s i → t i) :
      (∑ i, if s i then y i else 0) ≤ ∑ i, if t i then y i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : s i
    · simp [hi, hst i hi]
    · simp [hi]
  exact ((mono hp).trans h).trans (mono hq)

private def flowProbe {V : Type} (r : V → V → Prop) (D : Finset V) :
    V ⊕ Unit → V ⊕ Unit → Prop
  | .inl i, .inl j => r i j
  | .inl i, .inr _ => i ∈ D
  | .inr _, _ => False

private theorem flowProbe_oriented {V : Type} {r : V → V → Prop}
    (hr : IsOriented r) (D : Finset V) : IsOriented (flowProbe r D) := by
  constructor
  · intro x
    cases x with
    | inl i => exact hr.loopless i
    | inr u => exact id
  · intro x z hxz
    cases x <;> cases z
    · exact hr.asymmetric hxz
    · exact id
    · exact False.elim hxz
    · exact False.elim hxz

theorem flowBall_exact_completion_test {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (B : Finset V) (y : V → ℕ) :
    ((∀ k, flowCovered y (fun i => r i k) (fun i => k ∈ secondNeighbors r i)) ∧
     (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
       (fun i => i ∉ D ∧ ∃ j ∈ D, r i j))) ↔
    (∀ (W : Type) [Fintype W] (s : V ⊕ W → V ⊕ W → Prop), IsOriented s →
      (∀ i j, s (.inl i) (.inl j) ↔ r i j) →
      (∀ i (t : W), s (.inl i) (.inr t) → i ∈ B) →
      ∀ z, flowCovered y (fun i => s (.inl i) z)
        (fun i => z ∈ secondNeighbors s (.inl i))) := by
  classical
  constructor
  · intro h W _ s _ hbase hboundary z
    cases z with
    | inl k =>
      apply flowCovered_weaken (h.1 k)
      · exact fun i hi => (hbase i k).1 hi
      · intro i hi
        obtain ⟨hne, hn, j, hij, hjk⟩ := (template_mem_secondNeighbors r i k).1 hi
        exact (template_mem_secondNeighbors s _ _).2
          ⟨fun e => hne (Sum.inl.inj e), fun e => hn ((hbase i k).1 e),
           .inl j, (hbase i j).2 hij, (hbase j k).2 hjk⟩
    | inr t =>
      let D := Finset.univ.filter (fun i => s (.inl i) (.inr t))
      have hd (i : V) : i ∈ D ↔ s (.inl i) (.inr t) := by simp [D]
      have hD : D ⊆ B := fun i hi => hboundary i t ((hd i).1 hi)
      apply flowCovered_weaken (h.2 D hD)
      · exact fun i hi => (hd i).2 hi
      · rintro i ⟨hi, j, hj, hij⟩
        exact (template_mem_secondNeighbors s _ _).2
          ⟨by simp, fun e => hi ((hd i).2 e), .inl j, (hbase i j).2 hij, (hd j).1 hj⟩
  · intro h
    have test (D : Finset V) (hD : D ⊆ B) (z : V ⊕ Unit) :
        flowCovered y (fun i => flowProbe r D (.inl i) z)
          (fun i => z ∈ secondNeighbors (flowProbe r D) (.inl i)) :=
      h Unit (flowProbe r D) (flowProbe_oriented hr D) (fun _ _ => Iff.rfl)
        (fun _ _ hi => hD hi) z
    constructor
    · intro k
      apply flowCovered_weaken (test ∅ (Finset.empty_subset B) (.inl k))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨hne, hn, w, hiw, hwk⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j =>
          exact (template_mem_secondNeighbors r i k).2
            ⟨fun e => hne (congrArg (Sum.inl : V → V ⊕ Unit) e), hn, j, hiw, hwk⟩
        | inr t => exact False.elim hwk
    · intro D hD
      apply flowCovered_weaken (test D hD (.inr ()))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨_, hn, w, hiw, hwt⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j => exact ⟨hn, j, hwt, hiw⟩
        | inr t => exact False.elim hwt

noncomputable def flowPredSet {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ D, e i j)

private theorem flowPredSet_mem {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) (j : J) : j ∈ flowPredSet e D ↔ ∃ i ∈ D, e i j := by
  classical
  simp [flowPredSet]

private theorem flowPredSet_mono {I J : Type} [Fintype J] (e : I → J → Prop)
    {D T : Finset I} (h : D ⊆ T) : flowPredSet e D ⊆ flowPredSet e T := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := (flowPredSet_mem e D j).1 hj
  exact (flowPredSet_mem e T j).2 ⟨i, h hi, hij⟩

private def flowCopies {I : Type} (m : I → ℕ) (S : Finset I) :
    Finset (Σ i, Fin (m i)) :=
  S.sigma (fun _ => Finset.univ)

private theorem flowCopies_mem {I : Type} (m : I → ℕ) (S : Finset I)
    (x : Σ i, Fin (m i)) : x ∈ flowCopies m S ↔ x.1 ∈ S := by
  simp [flowCopies]

private theorem flowCopies_card {I : Type} (m : I → ℕ) (S : Finset I) :
    (flowCopies m S).card = ∑ i ∈ S, m i := by
  simp [flowCopies, Finset.card_sigma]

theorem flow_weighted_hall {I J : Type} [Fintype I] [Fintype J]
    (m : I → ℕ) (n : J → ℕ) (e : I → J → Prop) :
    (∀ D : Finset I, (∑ i ∈ D, m i) ≤ ∑ j ∈ flowPredSet e D, n j) ↔
    ∃ f : (Σ i, Fin (m i)) → (Σ j, Fin (n j)),
      Function.Injective f ∧ ∀ x, e x.1 (f x).1 := by
  classical
  let L := Σ i, Fin (m i)
  let R := Σ j, Fin (n j)
  let adj (x : L) : Finset R := Finset.univ.filter (fun z => e x.1 z.1)
  have hadj (x : L) (z : R) : z ∈ adj x ↔ e x.1 z.1 := by simp [adj]
  have hall : (∀ U : Finset L, U.card ≤ (U.biUnion adj).card) ↔
      ∃ f : L → R, Function.Injective f ∧ ∀ x, f x ∈ adj x :=
    Finset.all_card_le_biUnion_card_iff_existsInjective' adj
  have merge (U : Finset L) :
      U.biUnion adj = flowCopies n (flowPredSet e (U.image Sigma.fst)) := by
    ext z
    rw [flowCopies_mem, Finset.mem_biUnion, flowPredSet_mem]
    constructor
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x.1, Finset.mem_image_of_mem _ hx, (hadj x z).1 hxz⟩
    · rintro ⟨i, hi, hiz⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨x, hx, (hadj x z).2 hiz⟩
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := hall.mp (by
      intro U
      rw [merge, flowCopies_card]
      have sub : U ⊆ flowCopies m (U.image Sigma.fst) := fun x hx =>
        (flowCopies_mem _ _ x).2 (Finset.mem_image_of_mem _ hx)
      have hc := Finset.card_le_card sub
      rw [flowCopies_card] at hc
      exact hc.trans (h _))
    exact ⟨f, hf, fun x => (hadj x _).1 (he x)⟩
  · rintro ⟨f, hf, he⟩ D
    have hc := hall.mpr ⟨f, hf, fun x => (hadj x _).2 (he x)⟩ (flowCopies m D)
    rw [merge, flowCopies_card, flowCopies_card] at hc
    have sub : (flowCopies m D).image Sigma.fst ⊆ D := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (flowCopies_mem _ _ x).1 hx
    exact hc.trans (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
      (by intros; exact Nat.zero_le _))

private theorem flowCovered_sets_iff {V : Type} [Fintype V] (y : V → ℕ)
    (p q : V → Prop) (S T : Finset V)
    (hp : ∀ i, i ∈ S ↔ p i) (hq : ∀ i, i ∈ T ↔ q i) :
    flowCovered y p q ↔ (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i := by
  classical
  have mass (s : V → Prop) (D : Finset V) (hs : ∀ i, i ∈ D ↔ s i) :
      (∑ i, if s i then y i else 0) = ∑ i ∈ D, y i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hs i).symm
  unfold flowCovered
  rw [mass p S hp, mass q T hq]

theorem flow_exterior_cut_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (y : V → ℕ) (D : Finset V) :
    flowCovered y (fun i => i ∈ D) (fun i => i ∉ D ∧ ∃ j ∈ D, r i j) ↔
    2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ flowPredSet (fun b i => i = b ∨ r i b) D, y i := by
  classical
  let N := flowPredSet (fun b i => i = b ∨ r i b) D
  have memN (i : V) : i ∈ N ↔ ∃ j ∈ D, i = j ∨ r i j :=
    flowPredSet_mem _ D i
  have sub : D ⊆ N := fun i hi => (memN i).2 ⟨i, hi, Or.inl rfl⟩
  have diff (i : V) : i ∈ N \ D ↔ i ∉ D ∧ ∃ j ∈ D, r i j := by
    constructor
    · intro hi
      obtain ⟨hn, hd⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨j, hj, he⟩ := (memN i).1 hn
      rcases he with rfl | he
      · exact (hd hj).elim
      · exact ⟨hd, j, hj, he⟩
    · rintro ⟨hi, j, hj, hij⟩
      exact Finset.mem_sdiff.mpr ⟨(memN i).2 ⟨j, hj, Or.inr hij⟩, hi⟩
  calc
    _ ↔ ((∑ i ∈ D, y i) ≤ ∑ i ∈ N \ D, y i) :=
      flowCovered_sets_iff y _ _ D (N \ D) (fun _ => Iff.rfl) diff
    _ ↔ 2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ N, y i := by
      have hc : (∑ i ∈ N \ D, y i) + (∑ i ∈ D, y i) = ∑ i ∈ N, y i :=
        Finset.sum_sdiff sub
      omega

open Classical in
theorem flow_exterior_matching {V : Type} [Fintype V]
    (r : V → V → Prop) (B : Finset V) (y : V → ℕ) :
    (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
      (fun i => i ∉ D ∧ ∃ j ∈ D, r i j)) ↔
    ∃ f : (Σ b : V, Fin (if b ∈ B then 2 * y b else 0)) → (Σ i : V, Fin (y i)),
      Function.Injective f ∧ ∀ x, (f x).1 = x.1 ∨ r (f x).1 x.1 := by
  classical
  let m (i : V) := if i ∈ B then 2 * y i else 0
  let e (b i : V) := i = b ∨ r i b
  rw [← flow_weighted_hall m y e]
  have mass (D : Finset V) :
      (∑ i ∈ D, m i) = 2 * ∑ i ∈ D.filter (fun i => i ∈ B), y i := by
    rw [Finset.mul_sum, Finset.sum_filter]
  constructor
  · intro h D
    let T := D.filter (fun i => i ∈ B)
    have ht : T ⊆ B := fun i hi => (Finset.mem_filter.mp hi).2
    have sub : T ⊆ D := fun i hi => (Finset.mem_filter.mp hi).1
    rw [mass]
    exact ((flow_exterior_cut_iff r y T).mp (h T ht)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
        (by intros; exact Nat.zero_le _))
  · intro h D hD
    apply (flow_exterior_cut_iff r y D).mpr
    have hd : D.filter (fun i => i ∈ B) = D := by
      ext i
      exact Finset.mem_filter.trans ⟨And.left, fun hi => ⟨hi, hD hi⟩⟩
    have hc := h D
    rwa [mass, hd] at hc
```
