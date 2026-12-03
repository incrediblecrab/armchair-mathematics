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

def dxCut {V : Type} (r : V → V → Prop) (z x y : V) : Prop :=
  x ≠ z ∧ y ≠ z ∧ r x y

noncomputable def dxPrivate {V : Type} [Fintype V] (r : V → V → Prop)
    (z x : V) : Finset V := by
  classical
  exact (secondNeighbors r x).filter (fun w =>
    w ≠ z ∧ ¬ ∃ t, t ≠ z ∧ r x t ∧ r t w)

noncomputable def dxBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

theorem dx_surviving_second {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z) (w : V) :
    w ∈ secondNeighbors (dxCut r z) x ↔
      w ≠ z ∧ w ∈ secondNeighbors r x ∧ ∃ t, t ≠ z ∧ r x t ∧ r t w := by
  rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
  constructor
  · rintro ⟨hne, hn, t, hxt, htw⟩
    exact ⟨htw.2.1,
      ⟨hne, fun h => hn ⟨hx, htw.2.1, h⟩, t, hxt.2.2, htw.2.2⟩,
      t, hxt.2.1, hxt.2.2, htw.2.2⟩
  · rintro ⟨hw, ⟨hne, hn, _⟩, t, ht, hxt, htw⟩
    exact ⟨hne, fun h => hn h.2.2, t, ⟨hx, ht, hxt⟩, ⟨ht, hw, htw⟩⟩

theorem dx_card_loss {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z) :
    (firstNeighbors r x).card =
      (firstNeighbors (dxCut r z) x).card + dxBit (r x z) ∧
    (secondNeighbors r x).card =
      (secondNeighbors (dxCut r z) x).card + (dxPrivate r z x).card +
        dxBit (z ∈ secondNeighbors r x) := by
  classical
  have erase (s : Finset V) : s.card = (s.erase z).card + dxBit (z ∈ s) := by
    by_cases h : z ∈ s
    · simpa [dxBit, h] using (Finset.card_erase_add_one h).symm
    · simp [dxBit, h]
  have hf : (firstNeighbors r x).erase z = firstNeighbors (dxCut r z) x := by
    ext w
    simp [firstNeighbors, dxCut, hx]
  have hz : (z ∈ firstNeighbors r x) = r x z := propext (by simp [firstNeighbors])
  have hs : (secondNeighbors r x).erase z =
      secondNeighbors (dxCut r z) x ∪ dxPrivate r z x := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_union, dx_surviving_second r hx,
      dxPrivate, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hm⟩
      by_cases h : ∃ t, t ≠ z ∧ r x t ∧ r t w
      · exact Or.inl ⟨hw, hm, h⟩
      · exact Or.inr ⟨hm, hw, h⟩
    · rintro (⟨hw, hm, _⟩ | ⟨hm, hw, _⟩) <;> exact ⟨hw, hm⟩
  have hd : Disjoint (secondNeighbors (dxCut r z) x) (dxPrivate r z x) := by
    apply Finset.disjoint_left.mpr
    intro w hw hp
    exact (Finset.mem_filter.mp hp).2.2 ((dx_surviving_second r hx w).mp hw).2.2
  exact ⟨by simpa only [hf, hz] using erase (firstNeighbors r x),
    by simpa only [hs, Finset.card_union_of_disjoint hd] using erase (secondNeighbors r x)⟩

private theorem dx_no_private {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (ha : ¬ r x z) : (dxPrivate r z x).card = 0 := by
  classical
  by_contra hn
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hs, _, hpriv⟩ := Finset.mem_filter.mp hw
  obtain ⟨_, _, t, hxt, htw⟩ := (template_mem_secondNeighbors r x w).mp hs
  exact hpriv ⟨t, fun e => ha (e ▸ hxt), hxt, htw⟩

def dxZero {V : Type} [Fintype V] (r : V → V → Prop) (z x : V) : Prop :=
  r x z ∧ (firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
    (dxPrivate r z x).card = 0

def dxOne {V : Type} [Fintype V] (r : V → V → Prop) (z x : V) : Prop :=
  (r x z ∧
    (((firstNeighbors r x).card = (secondNeighbors r x).card + 2 ∧
       (dxPrivate r z x).card = 0) ∨
     ((firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
       (dxPrivate r z x).card = 1))) ∨
  (¬ r x z ∧ z ∉ secondNeighbors r x ∧
    (firstNeighbors r x).card = (secondNeighbors r x).card + 1)

theorem dx_zero_iff {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z)
    (hb : (secondNeighbors r x).card < (firstNeighbors r x).card) :
    (firstNeighbors (dxCut r z) x).card = (secondNeighbors (dxCut r z) x).card ↔
      dxZero r z x := by
  obtain ⟨hf, hs⟩ := dx_card_loss r hx
  unfold dxZero
  by_cases ha : r x z
  · have hz : z ∉ secondNeighbors r x :=
      fun h => ((template_mem_secondNeighbors r x z).mp h).2.1 ha
    simp only [dxBit, if_pos ha] at hf
    simp only [dxBit, if_neg hz, Nat.add_zero] at hs
    simp only [ha, true_and]
    omega
  · simp only [dxBit, if_neg ha, Nat.add_zero] at hf
    simp only [ha, false_and, iff_false]
    omega

theorem dx_one_iff {V : Type} [Fintype V] (r : V → V → Prop)
    {z x : V} (hx : x ≠ z)
    (hb : (secondNeighbors r x).card < (firstNeighbors r x).card) :
    (firstNeighbors (dxCut r z) x).card = (secondNeighbors (dxCut r z) x).card + 1 ↔
      dxOne r z x := by
  obtain ⟨hf, hs⟩ := dx_card_loss r hx
  unfold dxOne
  by_cases ha : r x z
  · have hz : z ∉ secondNeighbors r x :=
      fun h => ((template_mem_secondNeighbors r x z).mp h).2.1 ha
    simp only [dxBit, if_pos ha] at hf
    simp only [dxBit, if_neg hz, Nat.add_zero] at hs
    simp only [ha, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · intro he
      by_cases hp : (dxPrivate r z x).card = 0
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨hg, hp⟩ | ⟨hg, hp⟩) <;> omega
  · have hp := dx_no_private r ha
    simp only [dxBit, if_neg ha, Nat.add_zero] at hf
    by_cases hz : z ∈ secondNeighbors r x
    · simp only [dxBit, if_pos hz, hp, Nat.add_zero] at hs
      simp only [ha, hz, false_and, false_or, not_false_eq_true,
        not_true_eq_false, true_and, iff_false]
      omega
    · simp only [dxBit, if_neg hz, hp, Nat.add_zero] at hs
      simp only [ha, hz, false_and, false_or, not_false_eq_true, true_and]
      omega

def dxFullTest {V : Type} [Fintype V] (r : V → V → Prop) (z u : V) : Prop :=
  (∀ x, x ≠ z → dxZero r z x → r x u) ∧
  (∀ x, x ≠ z → dxOne r z x → u ∈ secondNeighbors r x →
    ¬ ∃ t, t ≠ z ∧ r x t ∧ r t u)

theorem dx_option_test {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hb : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card) (u : V) :
    let s := fun x y : V => r (some x) (some y)
    ((∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card → s x u) ∧
     (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card + 1 →
       u ∉ secondNeighbors s x)) ↔ dxFullTest r none (some u) := by
  classical
  dsimp only
  let s := fun x y : V => r (some x) (some y)
  let d := dxCut r none
  let e : V ↪ Option V := ⟨some, fun _ _ h => Option.some.inj h⟩
  have sf (x y : V) : some y ∈ firstNeighbors d (some x) ↔ y ∈ firstNeighbors s x := by
    simp [firstNeighbors, d, dxCut, s]
  have ss (x y : V) : some y ∈ secondNeighbors d (some x) ↔ y ∈ secondNeighbors s x := by
    rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
    constructor
    · rintro ⟨hn, ha, t, hxt, hty⟩
      cases t with
      | none => exact (hxt.2.1 rfl).elim
      | some t =>
        exact ⟨fun h => hn (congrArg some h), fun h => ha ⟨by simp, by simp, h⟩,
          t, hxt.2.2, hty.2.2⟩
    · rintro ⟨hn, ha, t, hxt, hty⟩
      exact ⟨fun h => hn (Option.some.inj h), fun h => ha h.2.2,
        some t, ⟨by simp, by simp, hxt⟩, ⟨by simp, by simp, hty⟩⟩
  have count (a : Finset (Option V)) (b : Finset V) (hn : none ∉ a)
      (hm : ∀ t : V, some t ∈ a ↔ t ∈ b) : a.card = b.card := by
    have eq : a = b.map e := by
      ext w
      rw [Finset.mem_map]
      cases w with
      | none =>
        constructor
        · intro h
          exact (hn h).elim
        · rintro ⟨t, _, ht⟩
          exact (Option.some_ne_none t (show some t = none from ht)).elim
      | some w =>
        constructor
        · intro h
          exact ⟨w, (hm w).mp h, rfl⟩
        · rintro ⟨t, ht, he⟩
          obtain rfl := Option.some.inj (show some t = some w from he)
          exact (hm t).mpr ht
    rw [eq, Finset.card_map]
  have cf (x : V) : (firstNeighbors d (some x)).card = (firstNeighbors s x).card :=
    count _ _ (by simp [firstNeighbors, d, dxCut]) (sf x)
  have cs (x : V) : (secondNeighbors d (some x)).card = (secondNeighbors s x).card :=
    count _ _ (fun h => ((dx_surviving_second r (Option.some_ne_none x) none).mp h).1 rfl)
      (ss x)
  have zero (x : V) : dxZero r none (some x) ↔
      (firstNeighbors s x).card = (secondNeighbors s x).card := by
    rw [← cf x, ← cs x]
    exact (dx_zero_iff r (Option.some_ne_none x) (hb _)).symm
  have one (x : V) : dxOne r none (some x) ↔
      (firstNeighbors s x).card = (secondNeighbors s x).card + 1 := by
    rw [← cf x, ← cs x]
    exact (dx_one_iff r (Option.some_ne_none x) (hb _)).symm
  have surv (x : V) : u ∈ secondNeighbors s x ↔ some u ∈ secondNeighbors r (some x) ∧
      ∃ t, t ≠ none ∧ r (some x) t ∧ r t (some u) := by
    rw [← ss x u]
    exact (dx_surviving_second r (Option.some_ne_none x) (some u)).trans
      ⟨And.right, fun h => ⟨Option.some_ne_none u, h⟩⟩
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · intro x hx hz
      cases x with
      | none => exact (hx rfl).elim
      | some x => exact h0 x ((zero x).mp hz)
    · intro x hx ho hu hp
      cases x with
      | none => exact (hx rfl).elim
      | some x => exact h1 x ((one x).mp ho) ((surv x).mpr ⟨hu, hp⟩)
  · rintro ⟨h0, h1⟩
    constructor
    · intro x hz
      exact h0 (some x) (Option.some_ne_none x) ((zero x).mpr hz)
    · intro x ho hu
      obtain ⟨hm, hp⟩ := (surv x).mp hu
      exact h1 (some x) (Option.some_ne_none x) ((one x).mpr ho) hm hp

theorem dx_nested_rejection {V : Type} [Fintype V] (r : V → V → Prop)
    {z u : V} (hin : ∀ t, t ≠ z → r t z → r t u) :
    ¬ dxFullTest r z u ↔
      ∃ x t, x ≠ z ∧ t ≠ z ∧
        (firstNeighbors r x).card = (secondNeighbors r x).card + 1 ∧
        ¬ r x z ∧ z ∉ secondNeighbors r x ∧ u ∈ secondNeighbors r x ∧
        r x t ∧ r t u ∧ ¬ r t z := by
  constructor
  · intro hfail
    by_contra hnone
    apply hfail
    constructor
    · intro x hx h0
      exact hin x hx h0.1
    · intro x hx h1 hu hpath
      obtain ⟨t, ht, hxt, htu⟩ := hpath
      rcases h1 with ⟨hxz, _⟩ | ⟨hn, hs, hg⟩
      · exact ((template_mem_secondNeighbors r x u).mp hu).2.1 (hin x hx hxz)
      · exact hnone ⟨x, t, hx, ht, hg, hn, hs, hu, hxt, htu, fun htz =>
          hs ((template_mem_secondNeighbors r x z).mpr ⟨hx.symm, hn, t, hxt, htz⟩)⟩
  · rintro ⟨x, t, hx, ht, hg, hn, hs, hu, hxt, htu, _⟩ hpass
    exact hpass.2 x hx (Or.inr ⟨hn, hs, hg⟩) hu ⟨t, ht, hxt, htu⟩

theorem dx_identical_surviving_columns_pass {V : Type} [Fintype V]
    (r : V → V → Prop) {z u : V} (hin : ∀ t, t ≠ z → (r t z ↔ r t u)) :
    dxFullTest r z u := by
  by_contra hfail
  obtain ⟨_, t, _, ht, _, _, _, _, _, htu, hnz⟩ :=
    (dx_nested_rejection r (fun i hi => (hin i hi).mp)).mp hfail
  exact hnz ((hin t ht).mpr htu)



end Problem
