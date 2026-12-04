```lean
namespace SquareRectangles

variable {V : Type} [Fintype V]

noncomputable def closedSquare (r : V → V → Prop) (i : V) : Finset V := by
  classical
  exact insert i (firstNeighbors r i ∪ secondNeighbors r i)

private theorem mem_square (r : V → V → Prop) (i j : V) :
    j ∈ closedSquare r i ↔ j = i ∨ r i j ∨ ∃ k, r i k ∧ r k j := by
  classical
  simp only [closedSquare, Finset.mem_insert, Finset.mem_union, firstNeighbors,
    secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private noncomputable def sources (A : V → Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun i => v ∈ A i

private theorem many_sources (A : V → Finset V) (a : V) (k : ℕ)
    (hk : ∀ i, k ≤ (A i).card) : ∃ v, k ≤ (sources A v).card := by
  classical
  have count (p : V → Prop) :
      (Finset.univ.filter p).card = ∑ i : V, if p i then (1 : ℕ) else 0 := by
    simp [← Finset.sum_filter]
  have mass : (∑ v : V, (sources A v).card) = ∑ i : V, (A i).card := calc
    _ = ∑ v : V, ∑ i : V, if v ∈ A i then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun v _ => count (fun i => v ∈ A i)
    _ = ∑ i : V, ∑ v : V, if v ∈ A i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : V, (A i).card := by
      apply Finset.sum_congr rfl
      intro i _
      have e : Finset.univ.filter (fun v => v ∈ A i) = A i := by ext; simp
      simpa only [e] using (count (fun v => v ∈ A i)).symm
  by_contra! h
  have lt (i : V) : (sources A i).card < (A i).card := (h i).trans_le (hk i)
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => (lt i).le)
    ⟨a, Finset.mem_univ _, lt a⟩)) mass

private def Anchored (D : V → Finset V) (a : V) (S T : Finset V) : Prop :=
  a ∈ S ∧ a ∈ T ∧ (∀ z ∈ S, z ∈ T → z = a) ∧ ∀ i ∈ S, ∀ j ∈ T, j ∈ D i

private theorem map_anchored {D : V → Finset V} {a : V} {S T : Finset V}
    (h : Anchored D a S T) (e : V ≃ V)
    (he : ∀ i j, j ∈ D i → e j ∈ D (e i)) :
    Anchored D (e a) (S.map e.toEmbedding) (T.map e.toEmbedding) := by
  refine ⟨Finset.mem_map.mpr ⟨a, h.1, rfl⟩,
    Finset.mem_map.mpr ⟨a, h.2.1, rfl⟩, ?_, ?_⟩
  · intro z hs ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp ht
    have ey : y = x := e.injective hyx
    subst y
    exact congrArg (fun u => e u) (h.2.2.1 x hx hy)
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact he i j (h.2.2.2 i hi j hj)

private theorem uncross [DecidableEq V] {D : V → Finset V} {a b : V}
    {S T U W : Finset V} (h : Anchored D a S T) (g : Anchored D b U W)
    (ha : a ∈ U) (hb : b ∈ T) :
    Anchored D a (S ∩ U) (T ∪ W) ∧ Anchored D b (S ∪ U) (T ∩ W) := by
  simp only [Anchored, Finset.mem_inter, Finset.mem_union] at *
  grind

private theorem rectangle_bound (D : V → Finset V)
    (hom : ∀ a b : V, ∃ e : V ≃ V, e a = b ∧ ∀ i j, j ∈ D i → e j ∈ D (e i))
    (a b : V) (S T : Finset V) (h : Anchored D a S T) :
    S.card + T.card ≤ (D b).card + 1 := by
  classical
  let pool : Finset (Finset V × Finset V) :=
    Finset.univ.filter fun p => ∃ i, Anchored D i p.1 p.2
  have adm {i : V} {s t : Finset V} (hi : Anchored D i s t) : (s,t) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i,hi⟩⟩
  obtain ⟨p, hp, hm⟩ := Finset.exists_max_image pool
    (fun z => z.1.card + z.2.card) (show pool.Nonempty from ⟨(S,T), adm h⟩)
  let d := p.1.card + p.2.card
  let best := pool.filter fun z => z.1.card + z.2.card = d
  have hp' : p ∈ best := Finset.mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨q, hq, hn⟩ := Finset.exists_max_image best (fun z => z.1.card) ⟨p,hp'⟩
  have bound {i : V} {s t : Finset V} (hi : Anchored D i s t) :
      s.card + t.card ≤ d := hm (s,t) (adm hi)
  have tie {i : V} {s t : Finset V} (hi : Anchored D i s t)
      (hs : s.card + t.card = d) : s.card ≤ q.1.card :=
    hn (s,t) (Finset.mem_filter.mpr ⟨adm hi,hs⟩)
  have hqp : q ∈ pool := (Finset.mem_filter.mp hq).1
  have hscore : q.1.card + q.2.card = d := (Finset.mem_filter.mp hq).2
  obtain ⟨c,hc⟩ : ∃ c, Anchored D c q.1 q.2 := (Finset.mem_filter.mp hqp).2
  choose e he hD using hom c
  let A (i : V) := q.1.map (e i).toEmbedding
  let B (i : V) := q.2.map (e i).toEmbedding
  have copy (i : V) : Anchored D i (A i) (B i) := by
    simpa only [he i] using map_anchored hc (e i) (hD i)
  have ca (i : V) : (A i).card = q.1.card := by simp [A]
  have cb (i : V) : (B i).card = q.2.card := by simp [B]
  -- A crossing of distinct anchors would increase the tie-breaking side
  -- without decreasing the optimal total size.
  have no_cross {i j : V} (hne : j ≠ i) (ha : i ∈ A j) (hb : j ∈ B i) : False := by
    obtain ⟨l,r⟩ := uncross (copy i) (copy j) ha hb
    have hl := bound l
    have hr := bound r
    have ea := Finset.card_union_add_card_inter (A i) (A j)
    have eb := Finset.card_union_add_card_inter (B i) (B j)
    rw [ca i, ca j] at ea
    rw [cb i, cb j] at eb
    have eqr : (A i ∪ A j).card + (B i ∩ B j).card = d := by omega
    have hub := tie r eqr
    have hlt : (A i).card < (A i ∪ A j).card := by
      apply Finset.card_lt_card
      refine lt_of_le_of_ne Finset.subset_union_left ?_
      intro eq
      have hj : j ∈ A i ∪ A j := Finset.mem_union_right _ (copy j).1
      rw [← eq] at hj
      exact hne ((copy i).2.2.1 j hj hb)
    rw [ca i] at hlt
    exact (not_lt_of_ge hub) hlt
  obtain ⟨z,hz⟩ := many_sources A a q.1.card (fun i => (ca i).ge)
  have cap : sources A z ∩ B z ⊆ ({z} : Finset V) := by
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hj
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact no_cross hne (by simpa [sources] using ha) hb
  have contain : sources A z ∪ B z ⊆ D z := by
    intro j hj
    rcases Finset.mem_union.mp hj with ha | hb
    · exact (copy j).2.2.2 z (by simpa [sources] using ha) j (copy j).2.1
    · exact (copy z).2.2.2 z (copy z).1 j hb
  obtain ⟨f,hf,hfD⟩ := hom z b
  have mapped : (D z).map f.toEmbedding ⊆ D b := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hj
    simpa only [hf] using hfD z u hu
  have climb : (D z).card ≤ (D b).card := by simpa using Finset.card_le_card mapped
  have small : (sources A z ∩ B z).card ≤ 1 := by simpa using Finset.card_le_card cap
  have un := Finset.card_le_card contain
  have eq := Finset.card_union_add_card_inter (sources A z) (B z)
  have bz := cb z
  have start := bound h
  omega

/-- Only the closed distance-at-most-two relation needs to be vertex-transitive;
the permutations need not preserve arcs. Every minimum-outdegree vertex then works. -/
theorem minimum_good_of_homogeneous_square {r : V → V → Prop} (hr : IsOriented r)
    (hom : ∀ a b : V, ∃ e : V ≃ V, e a = b ∧
      ∀ i j, j ∈ closedSquare r i → e j ∈ closedSquare r (e i))
    (m : V) (hm : ∀ i, (firstNeighbors r m).card ≤ (firstNeighbors r i).card) :
    (firstNeighbors r m).card ≤ (secondNeighbors r m).card := by
  classical
  let F := firstNeighbors r
  obtain ⟨a,ha⟩ := many_sources F m (F m).card hm
  let S := insert a (sources F a)
  let T := insert a (F a)
  have hs (x : V) : x ∈ S ↔ x = a ∨ r x a := by simp [S,sources,F,firstNeighbors]
  have ht (x : V) : x ∈ T ↔ x = a ∨ r a x := by simp [T,F,firstNeighbors]
  have rect : Anchored (closedSquare r) a S T := by
    refine ⟨(hs a).mpr (Or.inl rfl), (ht a).mpr (Or.inl rfl), ?_, ?_⟩
    · intro x hx hy
      by_contra hn
      exact hr.asymmetric (((hs x).mp hx).resolve_left hn) (((ht x).mp hy).resolve_left hn)
    · intro x hx y hy
      apply (mem_square r x y).mpr
      rcases (hs x).mp hx with ex | hx'
      · rcases (ht y).mp hy with ey | hy'
        · exact Or.inl (ey.trans ex.symm)
        · exact Or.inr (Or.inl (by simpa only [ex] using hy'))
      · rcases (ht y).mp hy with ey | hy'
        · exact Or.inr (Or.inl (by simpa only [ey] using hx'))
        · exact Or.inr (Or.inr ⟨a,hx',hy'⟩)
  have h := rectangle_bound (closedSquare r) hom a m S T rect
  have ns : a ∉ sources F a := by simp [sources,F,firstNeighbors,hr.loopless a]
  have nt : a ∉ F a := by simp [F,firstNeighbors,hr.loopless a]
  have cs : S.card = (sources F a).card + 1 := by simp [S,ns]
  have ct : T.card = (F a).card + 1 := by simp [T,nt]
  have dis : Disjoint (F m) (secondNeighbors r m) := by
    apply Finset.disjoint_left.mpr
    intro j hj h₂
    have edge : r m j := by simpa [F,firstNeighbors] using hj
    simpa [secondNeighbors,edge] using h₂
  have nmem : m ∉ F m ∪ secondNeighbors r m := by
    simp [F,firstNeighbors,secondNeighbors,hr.loopless m]
  have size : (closedSquare r m).card = (F m).card + (secondNeighbors r m).card + 1 := by
    change (insert m (F m ∪ secondNeighbors r m)).card = _
    simp [nmem, Finset.card_union_of_disjoint dis]
  have hma : (F m).card ≤ (F a).card := hm a
  change (F m).card ≤ (secondNeighbors r m).card
  omega

end SquareRectangles
```
