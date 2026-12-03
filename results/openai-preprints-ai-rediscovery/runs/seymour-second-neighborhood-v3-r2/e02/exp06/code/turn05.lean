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

namespace ModuleErasure

variable {V : Type} {r : V → V → Prop}

def Uniform (r : V → V → Prop) (M : Finset V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∉ M, (r x z ↔ r y z) ∧ (r z x ↔ r z y)

def eraseInside (r : V → V → Prop) (M : Finset V) (x y : V) : Prop :=
  r x y ∧ ¬ (x ∈ M ∧ y ∈ M)

def restrictTo (r : V → V → Prop) (M : Finset V) (x y : M) : Prop :=
  r x.val y.val

def Bad [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

noncomputable def arcs [Fintype V] (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun e => r e.1 e.2)

private theorem memFirst [Fintype V] {t : V → V → Prop} {x y : V} :
    y ∈ firstNeighbors t x ↔ t x y := by classical simp [firstNeighbors]

private theorem splitCard [DecidableEq V] (A M : Finset V) :
    (A \ M).card + (A ∩ M).card = A.card := by
  have hd : Disjoint (A \ M) (A ∩ M) := Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2)
  have he : (A \ M) ∪ (A ∩ M) = A := by
    ext z
    by_cases hz : z ∈ M <;> simp [hz]
  rw [← Finset.card_union_of_disjoint hd, he]

theorem restrict_counts [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (M : Finset V) (a : M) :
    (firstNeighbors (restrictTo r M) a).card = (firstNeighbors r a.val ∩ M).card ∧
    (secondNeighbors (restrictTo r M) a).card ≤ (secondNeighbors r a.val ∩ M).card := by
  classical
  let e : M ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hf : (firstNeighbors (restrictTo r M) a).map e = firstNeighbors r a.val ∩ M := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      have hay : restrictTo r M a y := (memFirst (t := restrictTo r M)).mp hy
      exact Finset.mem_inter.mpr ⟨(memFirst (t := r)).mpr hay, y.property⟩
    · intro hz
      obtain ⟨hy, hm⟩ := Finset.mem_inter.mp hz
      have haz : r a.val z := (memFirst (t := r)).mp hy
      exact Finset.mem_map.mpr ⟨⟨z, hm⟩,
        (memFirst (t := restrictTo r M) (x := a) (y := ⟨z, hm⟩)).mpr haz, rfl⟩
  have hs : (secondNeighbors (restrictTo r M) a).map e ⊆ secondNeighbors r a.val ∩ M := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hne, hn, u, hau, huy⟩ :=
      (template_mem_secondNeighbors (restrictTo r M) a y).mp hy
    exact Finset.mem_inter.mpr ⟨(template_mem_secondNeighbors r a.val y.val).mpr
      ⟨fun h => hne (Subtype.ext h), hn, u.val, hau, huy⟩, y.property⟩
  constructor
  · rw [← hf, Finset.card_map]
  · simpa only [Finset.card_map] using Finset.card_le_card hs

theorem erase_bad [Fintype V] [DecidableEq V] {M : Finset V}
    (hr : IsOriented r) (hm : Uniform r M) (bad : Bad r) {a : V} (ha : a ∈ M)
    (goodInside : (firstNeighbors r a ∩ M).card ≤ (secondNeighbors r a ∩ M).card) :
    Bad (eraseInside r M) := by
  have haBad := bad a
  have cs := splitCard (secondNeighbors r a) M
  have cf := splitCard (firstNeighbors r a) M
  have extBad : (secondNeighbors r a \ M).card < (firstNeighbors r a \ M).card := by omega
  intro x
  by_cases hx : x ∈ M
  · have hf : firstNeighbors (eraseInside r M) x = firstNeighbors r a \ M := by
      ext z
      rw [memFirst, Finset.mem_sdiff, memFirst]
      constructor
      · rintro ⟨hxz, h⟩
        have hz : z ∉ M := fun hz => h ⟨hx, hz⟩
        exact ⟨(hm x hx a ha z hz).1.mp hxz, hz⟩
      · rintro ⟨haz, hz⟩
        exact ⟨(hm x hx a ha z hz).1.mpr haz, fun h => hz h.2⟩
    have hs : secondNeighbors (eraseInside r M) x ⊆ secondNeighbors r a \ M := by
      intro z hz
      obtain ⟨_, hn, u, hxu, huz⟩ :=
        (template_mem_secondNeighbors (eraseInside r M) x z).mp hz
      have hu : u ∉ M := fun hu => hxu.2 ⟨hx, hu⟩
      have hau := (hm x hx a ha u hu).1.mp hxu.1
      have hzm : z ∉ M := by
        intro hzm
        exact hr.asymmetric ((hm x hx z hzm u hu).1.mp hxu.1) huz.1
      have hza : z ≠ a := fun e => hzm (e ▸ ha)
      have hnaz : ¬ r a z := fun h =>
        hn ⟨(hm x hx a ha z hzm).1.mpr h, fun h' => hzm h'.2⟩
      exact Finset.mem_sdiff.mpr ⟨(template_mem_secondNeighbors r a z).mpr
        ⟨hza, hnaz, u, hau, huz.1⟩, hzm⟩
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) extBad
  · have hf : firstNeighbors (eraseInside r M) x = firstNeighbors r x := by
      ext z
      simp only [memFirst, eraseInside, hx, false_and, not_false_eq_true, and_true]
    have hs : secondNeighbors (eraseInside r M) x ⊆ secondNeighbors r x := by
      intro z hz
      obtain ⟨hne, hn, u, hxu, huz⟩ :=
        (template_mem_secondNeighbors (eraseInside r M) x z).mp hz
      exact (template_mem_secondNeighbors r x z).mpr
        ⟨hne, fun h => hn ⟨h, fun h' => hx h'.1⟩, u, hxu.1, huz.1⟩
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) (bad x)

theorem minimal_module_independent [Fintype V]
    (hr : IsOriented r) (bad : Bad r)
    (minOrder : ∀ (T : Type) [Fintype T] [Nonempty T] (t : T → T → Prop),
      Fintype.card T < Fintype.card V → IsOriented t → ¬ Bad t)
    (minArcs : ∀ t : V → V → Prop,
      (arcs t).card < (arcs r).card → IsOriented t → ¬ Bad t)
    {M : Finset V} (hm : Uniform r M) (proper : ∃ z, z ∉ M) :
    ∀ x ∈ M, ∀ y ∈ M, ¬ r x y := by
  classical
  intro x hx y hy hxy
  have : Nonempty (↥M) := ⟨⟨x, hx⟩⟩
  have ltM : Fintype.card (↥M) < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    obtain ⟨z, hz⟩ := proper
    intro all
    obtain ⟨a, rfl⟩ := all z
    exact hz a.property
  have hro : IsOriented (restrictTo r M) :=
    ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩
  have hnb := minOrder (↥M) (restrictTo r M) ltM hro
  unfold Bad at hnb
  push Not at hnb
  obtain ⟨a, hag⟩ := hnb
  obtain ⟨hf, hs⟩ := restrict_counts r M a
  have hbad := erase_bad hr hm bad a.property (hf ▸ hag.trans hs)
  have heo : IsOriented (eraseInside r M) :=
    ⟨fun z h => hr.loopless z h.1, fun {_ _} h k => hr.asymmetric h.1 k.1⟩
  apply minArcs (eraseInside r M) _ heo hbad
  apply Finset.card_lt_card
  have memArc (t : V → V → Prop) (e : V × V) : e ∈ arcs t ↔ t e.1 e.2 := by simp [arcs]
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun e he => (memArc r e).mpr (((memArc _ e).mp he).1), ?_⟩
  intro eq
  have hin : (x,y) ∈ arcs r := (memArc r _).mpr hxy
  rw [← eq] at hin
  exact ((memArc _ _).mp hin).2 ⟨hx, hy⟩

end ModuleErasure



end Problem
