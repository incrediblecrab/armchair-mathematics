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

noncomputable def sources (A : V → Finset V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun i => v ∈ A i

theorem sum_sources (A : V → Finset V) :
    (∑ v : V, (sources A v).card) = ∑ i : V, (A i).card := by
  classical
  have count (s : Finset V) :
      (∑ i : V, if i ∈ s then (1 : ℕ) else 0) = s.card := by
    have eq : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  calc
    _ = ∑ v : V, ∑ i : V, if v ∈ A i then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← count (sources A v)]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : v ∈ A i <;> simp [sources, h]
    _ = ∑ i : V, ∑ v : V, if v ∈ A i then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ i : V, (A i).card := Finset.sum_congr rfl fun i _ => count (A i)

private theorem many_sources (A : V → Finset V) (a : V) (k : ℕ)
    (hk : ∀ i, k ≤ (A i).card) : ∃ v, k ≤ (sources A v).card := by
  classical
  by_contra! h
  have lt (i : V) : (sources A i).card < (A i).card := (h i).trans_le (hk i)
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => (lt i).le)
    ⟨a, Finset.mem_univ _, lt a⟩)) (sum_sources A)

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
    rw [← hf]
    exact hfD z u hu
  have climb : (D z).card ≤ (D b).card := by simpa using Finset.card_le_card mapped
  have small : (sources A z ∩ B z).card ≤ 1 := by simpa using Finset.card_le_card cap
  have un := Finset.card_le_card contain
  have eq := Finset.card_union_add_card_inter (sources A z) (B z)
  have bz := cb z
  have start := bound h
  omega

theorem envelope_bound {r : V → V → Prop} (hr : IsOriented r)
    (D : V → Finset V) (up : ∀ i j, j ∈ closedSquare r i → j ∈ D i)
    (hom : ∀ a b : V, ∃ e : V ≃ V, e a = b ∧ ∀ i j, j ∈ D i → e j ∈ D (e i))
    (a b : V) :
    (firstNeighbors r a).card + (sources (firstNeighbors r) a).card + 1 ≤
      (D b).card := by
  classical
  let F := firstNeighbors r
  let S := insert a (sources F a)
  let T := insert a (F a)
  have hs (x : V) : x ∈ S ↔ x = a ∨ r x a := by simp [S,sources,F,firstNeighbors]
  have ht (x : V) : x ∈ T ↔ x = a ∨ r a x := by simp [T,F,firstNeighbors]
  have rect : Anchored D a S T := by
    refine ⟨(hs a).mpr (Or.inl rfl), (ht a).mpr (Or.inl rfl), ?_, ?_⟩
    · intro x hx hy
      by_contra hn
      exact hr.asymmetric (((hs x).mp hx).resolve_left hn) (((ht x).mp hy).resolve_left hn)
    · intro x hx y hy
      apply up x y
      apply (mem_square r x y).mpr
      rcases (hs x).mp hx with ex | hx'
      · rcases (ht y).mp hy with ey | hy'
        · exact Or.inl (ey.trans ex.symm)
        · exact Or.inr (Or.inl (by simpa only [ex] using hy'))
      · rcases (ht y).mp hy with ey | hy'
        · exact Or.inr (Or.inl (by simpa only [ey] using hx'))
        · exact Or.inr (Or.inr ⟨a,hx',hy'⟩)
  have h := rectangle_bound D hom a b S T rect
  have ns : a ∉ sources F a := by simp [sources,F,firstNeighbors,hr.loopless a]
  have nt : a ∉ F a := by simp [F,firstNeighbors,hr.loopless a]
  have cs : S.card = (sources F a).card + 1 := by simp [S,ns]
  have ct : T.card = (F a).card + 1 := by simp [T,nt]
  change (F a).card + (sources F a).card + 1 ≤ (D b).card
  omega

theorem closedSquare_card {r : V → V → Prop} (hr : IsOriented r) (m : V) :
    (closedSquare r m).card =
      (firstNeighbors r m).card + (secondNeighbors r m).card + 1 := by
  classical
  have dis : Disjoint (firstNeighbors r m) (secondNeighbors r m) := by
    apply Finset.disjoint_left.mpr
    intro j hj h₂
    have edge : r m j := by simpa [firstNeighbors] using hj
    simpa [secondNeighbors,edge] using h₂
  have nmem : m ∉ firstNeighbors r m ∪ secondNeighbors r m := by
    simp [firstNeighbors,secondNeighbors,hr.loopless m]
  simp [closedSquare,nmem,Finset.card_union_of_disjoint dis]

theorem minimum_good_of_homogeneous_square {r : V → V → Prop} (hr : IsOriented r)
    (hom : ∀ a b : V, ∃ e : V ≃ V, e a = b ∧
      ∀ i j, j ∈ closedSquare r i → e j ∈ closedSquare r (e i))
    (m : V) (hm : ∀ i, (firstNeighbors r m).card ≤ (firstNeighbors r i).card) :
    (firstNeighbors r m).card ≤ (secondNeighbors r m).card := by
  obtain ⟨a,ha⟩ := many_sources (firstNeighbors r) m _ hm
  have h := envelope_bound hr (closedSquare r) (fun _ _ h => h) hom a m
  rw [closedSquare_card hr m] at h
  have hma := hm a
  omega

private theorem insert_bound {X : Type} [DecidableEq X] (x : X) (s : Finset X) :
    (insert x s).card ≤ s.card + 1 := by
  by_cases h : x ∈ s <;> simp [h]

theorem good_of_one_vertex_budget {W : Type} [Fintype W]
    {R : W → W → Prop} (hR : IsOriented R) (d : W) (p : V ↪ W)
    (cover : ∀ b, b ≠ d → ∃ j, p j = b)
    (budget : (∑ i : V, (firstNeighbors (fun a b : V => R (p a) (p b)) i).card) ≤
      ∑ i : V, (secondNeighbors R (p i)).card) :
    ∃ b, (firstNeighbors R b).card ≤ (secondNeighbors R b).card := by
  classical
  by_contra! bad
  let F := firstNeighbors (fun a b : V => R (p a) (p b))
  have keep (i : V) {b : W} (hb : b ∈ firstNeighbors R (p i)) (hne : b ≠ d) :
      b ∈ (F i).map p := by
    obtain ⟨j,rfl⟩ := cover b hne
    exact Finset.mem_map.mpr ⟨j, by simpa [F,firstNeighbors] using hb, rfl⟩
  have weak (i : V) : (secondNeighbors R (p i)).card ≤ (F i).card := by
    have sub : firstNeighbors R (p i) ⊆ insert d ((F i).map p) := by
      intro b hb
      by_cases hd : b = d
      · exact Finset.mem_insert.mpr (Or.inl hd)
      · exact Finset.mem_insert.mpr (Or.inr (keep i hb hd))
    have h := (Finset.card_le_card sub).trans (insert_bound d _)
    simp only [Finset.card_map] at h
    have hi := bad (p i)
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt (bad d))
  have hda : R d a := by simpa [firstNeighbors] using ha
  have had : a ≠ d := by
    intro h
    exact hR.loopless d (by simpa only [h] using hda)
  obtain ⟨k,rfl⟩ := cover a had
  have sub : firstNeighbors R (p k) ⊆ (F k).map p := by
    intro b hb
    apply keep k hb
    rintro rfl
    exact hR.asymmetric hda (by simpa [firstNeighbors] using hb)
  have hk : (firstNeighbors R (p k)).card ≤ (F k).card := by
    simpa only [Finset.card_map] using Finset.card_le_card sub
  exact (not_lt_of_ge budget) (Finset.sum_lt_sum (fun i _ => weak i)
    ⟨k, Finset.mem_univ _, (bad (p k)).trans_le hk⟩)

theorem good_of_homogeneous_core {W : Type} [Fintype W]
    {R : W → W → Prop} (hR : IsOriented R) (d : W) (p : V ↪ W)
    (cover : ∀ b, b ≠ d → ∃ j, p j = b)
    (D : V → Finset V)
    (up : ∀ i j, j ∈ closedSquare (fun a b : V => R (p a) (p b)) i → j ∈ D i)
    (down : ∀ i j, j ∈ D i → p j ∈ closedSquare R (p i))
    (hom : ∀ a b : V, ∃ e : V ≃ V, e a = b ∧ ∀ i j, j ∈ D i → e j ∈ D (e i)) :
    ∃ b, (firstNeighbors R b).card ≤ (secondNeighbors R b).card := by
  classical
  let r (a b : V) := R (p a) (p b)
  have hr : IsOriented r := ⟨fun i => hR.loopless (p i),
    fun {_ _} h => hR.asymmetric h⟩
  apply good_of_one_vertex_budget hR d p cover
  change (∑ i : V, (firstNeighbors r i).card) ≤ _
  rw [← sum_sources (firstNeighbors r)]
  apply Finset.sum_le_sum
  intro i _
  let F := (firstNeighbors r i).map p
  let S := secondNeighbors R (p i)
  have sub : (D i).map p ⊆ insert (p i) (F ∪ S) := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    have hj' := down i j hj
    simp only [closedSquare, Finset.mem_insert, Finset.mem_union] at hj'
    rcases hj' with eq | hf | hs
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · apply Finset.mem_insert.mpr
      apply Or.inr
      apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_map.mpr ⟨j, by simpa [r,firstNeighbors] using hf, rfl⟩)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hs)))
  have cap := (Finset.card_le_card sub).trans (insert_bound (p i) (F ∪ S))
  have un := Finset.card_union_le F S
  have cf : F.card = (firstNeighbors r i).card := by simp [F]
  simp only [Finset.card_map] at cap
  have row := envelope_bound hr D up hom i i
  change (sources (firstNeighbors r) i).card ≤ S.card
  omega

/-- Suppose each vertex of `C` has at most one outneighbor outside `C`.
In a counterexample, the gaps inside `C` are nonnegative, and every vertex
of `C` reaches a strictly positive gap in at most two steps *inside* `C`.
This applies in particular after deletion of any single vertex. -/
theorem thin_exit_local_obstruction {r : V → V → Prop} (hr : IsOriented r)
    (bad : ∀ i, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (C : Finset V)
    (thin : ∀ i ∈ C, ∀ b c : V, r i b → b ∉ C → r i c → c ∉ C → b = c) :
    let R := fun i j : V => r i j ∧ j ∈ C
    (∀ i ∈ C, (secondNeighbors R i).card ≤ (firstNeighbors R i).card) ∧
      ∀ i ∈ C, ∃ j ∈ closedSquare R i,
        (secondNeighbors R j).card < (firstNeighbors R j).card := by
  classical
  let R (i j : V) : Prop := r i j ∧ j ∈ C
  let F := firstNeighbors R
  let T := secondNeighbors R
  change (∀ i ∈ C, (T i).card ≤ (F i).card) ∧
    ∀ i ∈ C, ∃ j ∈ closedSquare R i, (T j).card < (F j).card
  have fm (i j : V) : j ∈ F i ↔ R i j := by simp [F,firstNeighbors]
  have ff (i j : V) : j ∈ firstNeighbors r i ↔ r i j := by simp [firstNeighbors]
  have tm (i j : V) : j ∈ T i ↔
      j ≠ i ∧ ¬ R i j ∧ ∃ u, R i u ∧ R u j := by simp [T,secondNeighbors]
  have tt (i j : V) : j ∈ secondNeighbors r i ↔
      j ≠ i ∧ ¬ r i j ∧ ∃ u, r i u ∧ r u j := by simp [secondNeighbors]
  have inside {i j : V} (hj : j ∈ T i) : j ∈ C := by
    obtain ⟨_,_,u,_,huj⟩ := (tm i j).mp hj
    exact huj.2
  have lift (i : V) : T i ⊆ secondNeighbors r i := by
    intro j hj
    obtain ⟨hne,hn,u,hiu,huj⟩ := (tm i j).mp hj
    exact (tt i j).mpr ⟨hne,fun e => hn ⟨e,huj.2⟩,u,hiu.1,huj.1⟩
  have cap (i : V) (hi : i ∈ C) : (firstNeighbors r i).card ≤ (F i).card + 1 := by
    let E := firstNeighbors r i \ C
    have small : E.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b hb c hc
      obtain ⟨hb₁,hb₂⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hc₁,hc₂⟩ := Finset.mem_sdiff.mp hc
      exact thin i hi b c ((ff i b).mp hb₁) hb₂ ((ff i c).mp hc₁) hc₂
    have sub : firstNeighbors r i ⊆ F i ∪ E := by
      intro b hb
      by_cases h : b ∈ C
      · exact Finset.mem_union.mpr (Or.inl ((fm i b).mpr ⟨(ff i b).mp hb,h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hb,h⟩))
    have h₁ := Finset.card_le_card sub
    have h₂ := Finset.card_union_le (F i) E
    omega
  have tight {i : V} (hi : i ∈ C) (h : (F i).card ≤ (T i).card) :
      T i = secondNeighbors r i ∧ ∃ d, r i d ∧ d ∉ C := by
    have h₁ := bad i
    have h₂ := cap i hi
    have h₃ := Finset.card_le_card (lift i)
    constructor
    · by_contra ne
      have hs := Finset.card_lt_card (lt_of_le_of_ne (lift i) ne)
      omega
    · by_contra! no
      have sub : firstNeighbors r i ⊆ F i := by
        intro b hb
        have edge := (ff i b).mp hb
        exact (fm i b).mpr ⟨edge,no b edge⟩
      have hs := Finset.card_le_card sub
      omega
  constructor
  · intro i hi
    have h₁ := cap i hi
    have h₂ := bad i
    have h₃ := Finset.card_le_card (lift i)
    omega
  intro i hi
  by_contra! h
  have self : i ∈ closedSquare R i := (mem_square R i i).mpr (Or.inl rfl)
  obtain ⟨ti,d,hid,hd⟩ := tight hi (h i self)
  have carry {a b z : V} (ta : T a = secondNeighbors r a)
      (ha : a ∈ C) (hb : b ∈ C) (reach : b ∈ closedSquare R i)
      (hab : r a b) (haz : r a z) (hz : z ∉ C) : r b z := by
    obtain ⟨c,hbc,hc⟩ := (tight hb (h b reach)).2
    have hac : r a c := by
      by_contra hn
      have hca : c ≠ a := by rintro rfl; exact hc ha
      have hs := (tt a c).mpr ⟨hca,hn,b,hab,hbc⟩
      rw [← ta] at hs
      exact hc (inside hs)
    have eq := thin a ha c z hac hc haz hz
    simpa only [eq] using hbc
  obtain ⟨b,hb⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt (bad d))
  have hdb := (ff d b).mp hb
  have hbi : b ≠ i := by
    intro e
    exact hr.asymmetric hid (by simpa only [e] using hdb)
  by_cases hib : r i b
  · have bc : b ∈ C := by
      by_contra nb
      have e := thin i hi b d hib nb hid hd
      exact hr.loopless d (by simpa only [e] using hdb)
    have reach := (mem_square R i b).mpr (Or.inr (Or.inl ⟨hib,bc⟩))
    exact hr.asymmetric hdb (carry ti hi bc reach hib hid hd)
  · have hs := (tt i b).mpr ⟨hbi,hib,d,hid,hdb⟩
    rw [← ti] at hs
    obtain ⟨_,_,u,hu,hb'⟩ := (tm i b).mp hs
    have ur := (mem_square R i u).mpr (Or.inr (Or.inl hu))
    have br := (mem_square R i b).mpr (Or.inr (Or.inr ⟨u,hu,hb'⟩))
    have ud := carry ti hi hu.2 ur hu.1 hid hd
    have tu := (tight hu.2 (h u ur)).1
    exact hr.asymmetric hdb (carry tu hu.2 hb'.2 br hb'.1 ud hd)

end SquareRectangles
```
