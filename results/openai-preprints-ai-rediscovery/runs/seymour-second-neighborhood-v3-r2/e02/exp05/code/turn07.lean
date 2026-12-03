import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


-- from e01/library/l00
private def localFork4 {V : Type} (r : V → V → Prop) (A : Finset V) (x : V) : Prop :=
  ∃ y ∈ A, ∃ z ∈ A, r x y ∧ r x z ∧ y ≠ z

private theorem fork_child4 {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    (A : Finset V) (hsize : A.card ≤ 4) {x y z : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : r x y) (hxz : r x z) (hyz : y ≠ z) :
    ¬ localFork4 r A y ∨ ¬ localFork4 r A z := by
  classical
  have ne {i j : V} (h : r i j) : i ≠ j := by
    rintro rfl
    exact hr.loopless _ h
  have one {b c : V} (hb : b ∈ A) (hc : c ∈ A) (hbc : b ≠ c)
      (hxb : r x b) (hxc : r x c) (hmiss : ¬ r b c) : ¬ localFork4 r A b := by
    rintro ⟨p, hp, q, hq, hbp, hbq, hpq⟩
    have hxp : x ≠ p := by
      rintro rfl
      exact hr.asymmetric hxb hbp
    have hxq : x ≠ q := by
      rintro rfl
      exact hr.asymmetric hxb hbq
    have hcp : c ≠ p := by
      rintro rfl
      exact hmiss hbp
    have hcq : c ≠ q := by
      rintro rfl
      exact hmiss hbq
    have sub : ({x, b, c, p, q} : Finset V) ⊆ A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hfive : ({x, b, c, p, q} : Finset V).card = 5 := by
      simp [ne hxb, ne hxc, hxp, hxq, hbc, ne hbp, ne hbq, hcp, hcq, hpq]
    have := Finset.card_le_card sub
    omega
  by_cases e : r y z
  · exact Or.inr (one hz hy hyz.symm hxz hxy (hr.asymmetric e))
  · exact Or.inl (one hy hz hyz hxy hxz e)

theorem exists_good_of_outdegree_le_four {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hsmall : ∃ w, (firstNeighbors r w).card ≤ 4) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  classical
  let N := firstNeighbors r
  let S := secondNeighbors r
  change ∃ v, (N v).card ≤ (S v).card
  by_contra hnone
  have bad (x : V) : (S x).card < (N x).card :=
    lt_of_not_ge (fun h => hnone ⟨x, h⟩)
  have ne {x y : V} (h : r x y) : x ≠ y := by
    rintro rfl
    exact hr.loopless _ h
  have nmem (x y : V) : y ∈ N x ↔ r x y := by simp [N, firstNeighbors]
  have smem (x z : V) : z ∈ S x ↔ z ≠ x ∧ ¬ r x z ∧ ∃ y, r x y ∧ r y z := by
    simp [S, secondNeighbors]
  have outside {x y z : V} (hxy : r x y) (hyz : r y z) (hout : z ∉ N x) :
      z ∈ S x := by
    apply (smem x z).2
    refine ⟨?_, fun h => hout ((nmem x z).2 h), y, hxy, hyz⟩
    rintro rfl
    exact hr.asymmetric hxy hyz
  obtain ⟨v, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun x => (N x).card) Finset.univ_nonempty
  have minimum (x : V) : (N v).card ≤ (N x).card := hmin x (Finset.mem_univ x)
  obtain ⟨w, hw⟩ := hsmall
  have hvsmall : (N v).card ≤ 4 := le_trans (minimum w) hw
  have noSink (x : V) (hm : (N x).card = (N v).card) {y : V} (hy : y ∈ N x) :
      ∃ z ∈ N x, r y z := by
    by_contra hn
    have sub : N y ⊆ S x := by
      intro z hz
      have hyz := (nmem y z).1 hz
      exact outside ((nmem x y).1 hy) hyz (fun h => hn ⟨z, h, hyz⟩)
    have := Finset.card_le_card sub
    have := minimum y
    have := bad x
    omega
  have rigid (x : V) (hm : (N x).card = (N v).card) {a : V} (ha : a ∈ N x)
      (thin : ¬ localFork4 r (N x) a) :
      ∃ b ∈ N x, r a b ∧ N a = insert b (S x) ∧ (N a).card = (N v).card := by
    obtain ⟨b, hb, hab⟩ := noSink x hm ha
    have sub : N a ⊆ insert b (S x) := by
      intro z hz
      have haz := (nmem a z).1 hz
      by_cases hin : z ∈ N x
      · have heq : z = b := by
          by_contra hne
          exact thin ⟨z, hin, b, hb, haz, hab, hne⟩
        exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert.mpr (Or.inr (outside ((nmem x a).1 ha) haz hin))
    have cap : (insert b (S x)).card ≤ (S x).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_le_card sub
    have := minimum a
    have := bad x
    exact ⟨b, hb, hab, Finset.eq_of_subset_of_card_le sub (by omega), by omega⟩
  have full (x : V) (hm : (N x).card = (N v).card) {a : V} (ha : a ∈ N x)
      (thin : ¬ localFork4 r (N x) a) (z : V) (hz : z ∈ S x) : r a z := by
    obtain ⟨b, _, _, heq, _⟩ := rigid x hm ha thin
    apply (nmem a z).1
    rw [heq]
    exact Finset.mem_insert.mpr (Or.inr hz)
  have child {x : V} (hx : x ∈ N v) :
      ∃ y ∈ N v, r x y ∧ (¬ localFork4 r (N v) x ∨ ¬ localFork4 r (N v) y) := by
    by_cases h : localFork4 r (N v) x
    · obtain ⟨p, hp, q, hq, hxp, hxq, hpq⟩ := h
      rcases fork_child4 hr (N v) hvsmall hx hp hq hxp hxq hpq with h | h
      · exact ⟨p, hp, hxp, Or.inr h⟩
      · exact ⟨q, hq, hxq, Or.inr h⟩
    · obtain ⟨y, hy, hxy⟩ := noSink v rfl hx
      exact ⟨y, hy, hxy, Or.inl h⟩
  have two {x y : V} (hx : x ∈ N v) (hy : y ∈ N v) (hxy : r x y) :
      localFork4 r (S v) y := by
    have nx : x ∉ N y := fun h => hr.asymmetric hxy ((nmem y x).1 h)
    have ny : y ∉ N y := fun h => hr.loopless y ((nmem y y).1 h)
    have sub : insert x (insert y (N y ∩ N v)) ⊆ N v := by
      intro t ht
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | rfl | h
      · exact hx
      · exact hy
      · exact (Finset.mem_inter.mp h).2
    have hc : (insert x (insert y (N y ∩ N v))).card = (N y ∩ N v).card + 2 := by
      simp [ne hxy, nx, ny, Nat.add_assoc]
    have split : N y ⊆ (N y ∩ N v) ∪ (N y \ N v) := by
      intro t ht
      by_cases hin : t ∈ N v
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨ht, hin⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ht, hin⟩))
    have hle := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
    have := Finset.card_le_card sub
    have := minimum y
    have ht : 1 < (N y \ N v).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp ht
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_sdiff.mp hq
    have hvy := (nmem v y).1 hy
    have hyp := (nmem y p).1 hp₁
    have hyq := (nmem y q).1 hq₁
    exact ⟨p, outside hvy hyp hp₂, q, outside hvy hyq hq₂, hyp, hyq, hpq⟩
  have hex : ∃ a ∈ N v, ¬ localFork4 r (N v) a := by
    have := bad v
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (N v).card by omega)
    obtain ⟨j, hj, _, h⟩ := child hi
    exact h.elim (fun h => ⟨i, hi, h⟩) (fun h => ⟨j, hj, h⟩)
  obtain ⟨a, ha, hthin⟩ := hex
  obtain ⟨b, hb, hab, hNa, hdeg⟩ := rigid v rfl ha hthin
  obtain ⟨d, hd, hbd, hcase⟩ := child hb
  have reaches : d ∈ S a := by
    apply outside hab hbd
    rw [hNa, Finset.mem_insert]
    rintro (e | hs)
    · exact (ne hbd).symm e
    · exact ((smem v d).1 hs).2.1 ((nmem v d).1 hd)
  have common : ∃ p ∈ S v, ∃ q ∈ S v, r b p ∧ r b q ∧ r d p ∧ r d q ∧ p ≠ q := by
    rcases hcase with h | h
    · obtain ⟨p, hp, q, hq, hdp, hdq, hpq⟩ := two hb hd hbd
      exact ⟨p, hp, q, hq, full v rfl hb h p hp, full v rfl hb h q hq, hdp, hdq, hpq⟩
    · obtain ⟨p, hp, q, hq, hbp, hbq, hpq⟩ := two ha hb hab
      exact ⟨p, hp, q, hq, hbp, hbq, full v rfl hd h p hp, full v rfl hd h q hq, hpq⟩
  obtain ⟨p, hp, q, hq, hbp, hbq, hdp, hdq, hpq⟩ := common
  have up {s : V} (hs : s ∈ S v) : s ∈ N a := by
    rw [hNa]
    exact Finset.mem_insert.mpr (Or.inr hs)
  rcases fork_child4 hr (N a) (by omega) ((nmem a b).2 hab) (up hp) (up hq)
      hbp hbq hpq with h | h
  · exact hr.asymmetric hdp (full a hdeg (up hp) h d reaches)
  · exact hr.asymmetric hdq (full a hdeg (up hq) h d reaches)

-- from e01/library/l01
def templateBlowup {V : Type} (F : V → Type) (r : V → V → Prop)
    (a b : Sigma F) : Prop := r a.1 b.1

theorem templateBlowup_oriented {V : Type} (F : V → Type)
    {r : V → V → Prop} (hr : IsOriented r) : IsOriented (templateBlowup F r) :=
  ⟨fun a => hr.loopless a.1, fun {_ _} h => hr.asymmetric h⟩

theorem template_mem_secondNeighbors {V : Type} [Fintype V]
    (r : V → V → Prop) (v w : V) :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  unfold secondNeighbors
  exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem templateBlowup_cards {V : Type} [Fintype V] (F : V → Type)
    [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (r : V → V → Prop) (hr : IsOriented r) (v : Sigma F) :
    (firstNeighbors (templateBlowup F r) v).card =
        ∑ j ∈ firstNeighbors r v.1, Fintype.card (F j) ∧
    (secondNeighbors (templateBlowup F r) v).card =
        ∑ j ∈ secondNeighbors r v.1, Fintype.card (F j) := by
  classical
  have h₁ : firstNeighbors (templateBlowup F r) v =
      (firstNeighbors r v.1).sigma (fun j => (Finset.univ : Finset (F j))) := by
    ext z
    simp [firstNeighbors, templateBlowup]
  have h₂ : secondNeighbors (templateBlowup F r) v =
      (secondNeighbors r v.1).sigma (fun j => (Finset.univ : Finset (F j))) := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨_, hn, u, ha, hb⟩ :=
        (template_mem_secondNeighbors (templateBlowup F r) v z).mp hz
      change r v.1 u.1 at ha
      change r u.1 z.1 at hb
      apply Finset.mem_sigma.mpr
      refine ⟨(template_mem_secondNeighbors r v.1 z.1).mpr ?_, Finset.mem_univ _⟩
      refine ⟨?_, hn, u.1, ha, hb⟩
      intro e
      exact hr.asymmetric ha (by simpa only [e] using hb)
    · intro hz
      obtain ⟨hne, hn, i, ha, hb⟩ :=
        (template_mem_secondNeighbors r v.1 z.1).mp (Finset.mem_sigma.mp hz).1
      apply (template_mem_secondNeighbors (templateBlowup F r) v z).mpr
      exact ⟨fun e => hne (congrArg Sigma.fst e), hn,
        (⟨i, Classical.choice (inferInstance : Nonempty (F i))⟩ : Sigma F), ha, hb⟩
  simp [h₁, h₂, Finset.card_sigma]

theorem template_mass_transpose {V : Type} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (w y : V → ℕ) :
    (∑ i, y i * ∑ j ∈ N i, w j) =
      ∑ j, (∑ i, if j ∈ N i then y i else 0) * w j := by
  have ht (i : V) : (∑ j ∈ N i, w j) = ∑ j, if j ∈ N i then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ N i) = N i := by ext j; simp
    rw [← Finset.sum_filter, he]
  simp_rw [ht, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j ∈ N i <;> simp [h]

theorem weighted_good_of_template_certificate {V : Type} [Fintype V] [DecidableEq V]
    (A B : V → Finset V) (w y : V → ℕ) (hy : ∃ i, 0 < y i)
    (hc : ∀ j, (∑ i, if j ∈ A i then y i else 0) ≤
               (∑ i, if j ∈ B i then y i else 0)) :
    ∃ i, (∑ j ∈ A i, w j) ≤ ∑ j ∈ B i, w j := by
  obtain ⟨i, hi⟩ := hy
  by_contra! hbad
  have hlt : (∑ k, y k * ∑ j ∈ B k, w j) < ∑ k, y k * ∑ j ∈ A k, w j :=
    Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ (hbad k).le)
      ⟨i, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left (hbad i) hi⟩
  rw [template_mass_transpose B w y, template_mass_transpose A w y] at hlt
  exact (not_lt_of_ge (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hc j))) hlt

theorem templateBlowup_good_of_certificate {V : Type} [Fintype V] [DecidableEq V]
    (F : V → Type) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (r : V → V → Prop) (hr : IsOriented r) (y : V → ℕ) (hy : ∃ i, 0 < y i)
    (hc : ∀ j, (∑ i, if j ∈ firstNeighbors r i then y i else 0) ≤
               (∑ i, if j ∈ secondNeighbors r i then y i else 0)) :
    ∃ v, (firstNeighbors (templateBlowup F r) v).card ≤
         (secondNeighbors (templateBlowup F r) v).card := by
  obtain ⟨i, hi⟩ := weighted_good_of_template_certificate
    (firstNeighbors r) (secondNeighbors r) (fun j => Fintype.card (F j)) y hy hc
  let v : Sigma F := ⟨i, Classical.choice (inferInstance : Nonempty (F i))⟩
  obtain ⟨hf, hs⟩ := templateBlowup_cards F r hr v
  exact ⟨v, by rw [hf, hs]; exact hi⟩

private theorem fiveSet_arc_bound {V : Type} [Fintype V] [DecidableEq V]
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
  have cap := fiveSet_arc_bound r hr B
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
    have hi := fiveSet_arc_bound r hr C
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



end Problem
