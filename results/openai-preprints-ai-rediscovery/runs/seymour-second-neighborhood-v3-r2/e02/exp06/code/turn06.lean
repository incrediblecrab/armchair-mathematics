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

namespace ModuleReduction

variable {V Q : Type} {r : V → V → Prop} {s : Q → Q → Prop} {p : V → Q}

def Two {T : Type} (t : T → T → Prop) (x z : T) : Prop :=
  ¬ t x z ∧ ∃ y, t x y ∧ t y z

theorem two_diag (hr : IsOriented r) (x : V) : ¬ Two r x x := by
  rintro ⟨_, y, hxy, hyx⟩
  exact hr.asymmetric hxy hyx

theorem two_mem [Fintype V] (hr : IsOriented r) (x z : V) :
    z ∈ secondNeighbors r x ↔ Two r x z := by
  rw [template_mem_secondNeighbors]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    exact two_diag hr _ h

structure Projection {V Q : Type} (r : V → V → Prop) (s : Q → Q → Prop)
    (p : V → Q) : Prop where
  onto : Function.Surjective p
  cross : ∀ {x z}, p x ≠ p z → (r x z ↔ s (p x) (p z))

abbrev Fiber {V Q : Type} (p : V → Q) (i : Q) := {x : V // p x = i}

def fiberRel (r : V → V → Prop) (p : V → Q) (i : Q) (x z : Fiber p i) : Prop :=
  r x.val z.val

theorem fiber_oriented (hr : IsOriented r) (p : V → Q) (i : Q) :
    IsOriented (fiberRel r p i) :=
  ⟨fun x => hr.loopless x.val, fun {_ _} h => hr.asymmetric h⟩

theorem two_cross (D : Projection r s p) (hs : IsOriented s)
    {x z : V} (hxz : p x ≠ p z) : Two r x z ↔ Two s (p x) (p z) := by
  have ne {i j : Q} (h : s i j) : i ≠ j := by
    rintro rfl
    exact hs.loopless _ h
  constructor
  · rintro ⟨hn, y, hxy, hyz⟩
    have hns : ¬ s (p x) (p z) := fun h => hn ((D.cross hxz).2 h)
    by_cases h : p x = p y
    · have h' : p y ≠ p z := by simpa only [← h] using hxz
      have e := (D.cross h').1 hyz
      exact False.elim (hns (by simpa only [← h] using e))
    by_cases h' : p y = p z
    · have e := (D.cross h).1 hxy
      exact False.elim (hns (by simpa only [h'] using e))
    exact ⟨hns, p y, (D.cross h).1 hxy, (D.cross h').1 hyz⟩
  · rintro ⟨hn, j, hxj, hjz⟩
    obtain ⟨y, rfl⟩ := D.onto j
    exact ⟨fun h => hn ((D.cross hxz).1 h), y,
      (D.cross (ne hxj)).2 hxj, (D.cross (ne hjz)).2 hjz⟩

theorem two_fiber (D : Projection r s p) (hs : IsOriented s) (i : Q)
    (x z : Fiber p i) :
    Two r x.val z.val ↔ Two (fiberRel r p i) x z := by
  constructor
  · rintro ⟨hn, y, hxy, hyz⟩
    by_cases hy : p y = i
    · exact ⟨hn, ⟨y, hy⟩, hxy, hyz⟩
    · have hx : p x.val ≠ p y := by simpa only [x.property] using Ne.symm hy
      have hz : p y ≠ p z.val := by simpa only [z.property] using hy
      have h₁ := (D.cross hx).1 hxy
      have h₂ := (D.cross hz).1 hyz
      rw [x.property] at h₁
      rw [z.property] at h₂
      exact False.elim (hs.asymmetric h₁ h₂)
  · rintro ⟨hn, y, hxy, hyz⟩
    exact ⟨hn, y.val, hxy, hyz⟩

noncomputable def coeff {T : Type} (t : T → T → Prop) (x z : T) : ℤ := by
  classical
  exact if t x z then 1 else if Two t x z then -1 else 0

noncomputable def gap {T : Type} [Fintype T] (t : T → T → Prop) (w : T → ℕ)
    (x : T) : ℤ := ∑ z, coeff t x z * (w z : ℤ)

theorem coeff_self (hs : IsOriented s) (i : Q) : coeff s i i = 0 := by
  classical
  simp [coeff, hs.loopless i, two_diag hs i]

theorem coeff_cross (D : Projection r s p) (hs : IsOriented s)
    {x z : V} (h : p x ≠ p z) : coeff r x z = coeff s (p x) (p z) := by
  classical
  simp only [coeff, D.cross h, two_cross D hs h]

theorem coeff_fiber (D : Projection r s p) (hs : IsOriented s) (i : Q)
    (x z : Fiber p i) : coeff r x.val z.val = coeff (fiberRel r p i) x z := by
  classical
  by_cases ha : r x.val z.val
  · have hb : fiberRel r p i x z := ha
    simp [coeff, ha, hb]
  · have hb : ¬ fiberRel r p i x z := ha
    by_cases ht : Two r x.val z.val
    · have hu := (two_fiber D hs i x z).mp ht
      simp [coeff, ha, hb, ht, hu]
    · have hu : ¬ Two (fiberRel r p i) x z := fun h => ht ((two_fiber D hs i x z).mpr h)
      rw [coeff, if_neg ha, if_neg ht, coeff, if_neg hb, if_neg hu]

section Finite

variable [Fintype V] [Fintype Q] [DecidableEq Q]

noncomputable def mass (p : V → Q) (w : V → ℕ) (i : Q) : ℕ :=
  ∑ z : Fiber p i, w z.val

theorem sum_byFiber (p : V → Q) (f : V → ℤ) :
    (∑ z, f z) = ∑ j : Q, ∑ z : Fiber p j, f z.val := by
  let e := Equiv.sigmaFiberEquiv p
  calc
    _ = ∑ z : Sigma (Fiber p), f (e z) := (e.sum_comp f).symm
    _ = _ := Fintype.sum_sigma _

theorem gap_projection (D : Projection r s p) (hs : IsOriented s)
    (w : V → ℕ) (i : Q) (x : Fiber p i) :
    gap r w x.val = gap s (mass p w) i +
      gap (fiberRel r p i) (fun z => w z.val) x := by
  let g := gap (fiberRel r p i) (fun z => w z.val) x
  have cell (j : Q) :
      (∑ z : Fiber p j, coeff r x.val z.val * (w z.val : ℤ)) =
      coeff s i j * (mass p w j : ℤ) + (if j = i then g else 0) := by
    by_cases h : j = i
    · subst j
      simp only [coeff_self hs i, zero_mul, zero_add]
      change _ = ∑ z : Fiber p i, coeff (fiberRel r p i) x z * (w z.val : ℤ)
      exact Finset.sum_congr rfl fun z _ => by rw [coeff_fiber D hs i x z]
    · rw [if_neg h, add_zero]
      simp only [mass, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hne : p x.val ≠ p z.val := by
        simpa only [x.property, z.property] using Ne.symm h
      rw [coeff_cross D hs hne, x.property, z.property]
  calc
    gap r w x.val = ∑ j : Q, ∑ z : Fiber p j, coeff r x.val z.val * (w z.val : ℤ) :=
      sum_byFiber p _
    _ = ∑ j : Q, (coeff s i j * (mass p w j : ℤ) + (if j = i then g else 0)) :=
      Finset.sum_congr rfl fun j _ => cell j
    _ = _ := by rw [Finset.sum_add_distrib]; simp [gap, g]

def NoSmaller (n : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (t : T → T → Prop) (a : T → ℕ),
    Fintype.card T < n → IsOriented t → (∀ z, 0 < a z) →
    ¬ (∀ x, 0 < gap t a x)

theorem minimal_projection_injective [Nontrivial Q]
    (D : Projection r s p) (hr : IsOriented r) (hs : IsOriented s)
    (w : V → ℕ) (hw : ∀ z, 0 < w z) (bad : ∀ x, 0 < gap r w x)
    (minimal : NoSmaller (Fintype.card V)) : Function.Injective p := by
  classical
  by_contra hn
  let f (j : Q) := Classical.choose (D.onto j)
  have secp (j : Q) : p (f j) = j := Classical.choose_spec (D.onto j)
  have ltQ : Fintype.card Q < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective f
    · intro j k e
      simpa only [secp] using congrArg p e
    · intro all
      apply hn
      intro x z hxz
      obtain ⟨j, rfl⟩ := all x
      obtain ⟨k, rfl⟩ := all z
      exact congrArg f (by simpa only [secp] using hxz)
  have mp (i : Q) : 0 < mass p w i := by
    let a : Fiber p i := ⟨f i, secp i⟩
    exact lt_of_lt_of_le (hw a.val) (Finset.single_le_sum
      (fun (z : Fiber p i) _ => Nat.zero_le (w z.val)) (Finset.mem_univ a))
  apply minimal Q s (mass p w) ltQ hs mp
  intro i
  have ltF : Fintype.card (Fiber p i) < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    obtain ⟨j, hji⟩ := exists_ne i
    intro surj
    obtain ⟨y, hy⟩ := surj (f j)
    exact hji ((secp j).symm.trans ((congrArg p hy).symm.trans y.property))
  have : Nonempty (Fiber p i) := ⟨⟨f i, secp i⟩⟩
  have H := minimal (Fiber p i) (fiberRel r p i) (fun z => w z.val)
    ltF (fiber_oriented hr p i) (fun z => hw z.val)
  by_contra! h
  apply H
  intro x
  have hh := bad x.val
  rw [gap_projection D hs w i x] at hh
  omega

end Finite

def IsModule (r : V → V → Prop) (M : Finset V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∉ M, (r x z ↔ r y z) ∧ (r z x ↔ r z y)

abbrev Reps (M : Finset V) (a : V) := {x : V // x ∉ M ∨ x = a}

noncomputable def collapse (M : Finset V) (a x : V) : Reps M a := by
  classical
  exact if h : x ∈ M then ⟨a, Or.inr rfl⟩ else ⟨x, Or.inl h⟩

theorem collapse_projection {M : Finset V} (hm : IsModule r M) {a : V} (ha : a ∈ M) :
    Projection r (fun x z : Reps M a => r x.val z.val) (collapse M a) := by
  classical
  constructor
  · intro y
    refine ⟨y.val, Subtype.ext ?_⟩
    by_cases hy : y.val ∈ M
    · have he : y.val = a := y.property.elim (fun hn => (hn hy).elim) id
      simpa only [collapse, dif_pos hy] using he.symm
    · simp [collapse, hy]
  · intro x z hne
    by_cases hx : x ∈ M <;> by_cases hz : z ∈ M
    · exact False.elim (hne (by simp [collapse, hx, hz]))
    · simpa only [collapse, dif_pos hx, dif_neg hz] using (hm x hx a ha z hz).1
    · simpa only [collapse, dif_neg hx, dif_pos hz] using (hm z hz a ha x hx).2
    · simp [collapse, hx, hz]

theorem minimal_module_subsingleton [Fintype V]
    (hr : IsOriented r) (w : V → ℕ) (hw : ∀ z, 0 < w z)
    (bad : ∀ x, 0 < gap r w x) (minimal : NoSmaller (Fintype.card V))
    {M : Finset V} (hm : IsModule r M) (proper : ∃ z, z ∉ M) :
    ∀ a ∈ M, ∀ b ∈ M, a = b := by
  classical
  intro a ha b hb
  obtain ⟨z, hz⟩ := proper
  let i : Reps M a := ⟨a, Or.inr rfl⟩
  let j : Reps M a := ⟨z, Or.inl hz⟩
  have ne : i ≠ j := by
    intro he
    have eq : a = z := congrArg Subtype.val he
    exact hz (eq ▸ ha)
  have : Nontrivial (Reps M a) := ⟨⟨i, j, ne⟩⟩
  have hs : IsOriented (fun x y : Reps M a => r x.val y.val) :=
    ⟨fun x => hr.loopless x.val, fun {_ _} h => hr.asymmetric h⟩
  apply minimal_projection_injective (collapse_projection hm ha) hr hs w hw bad minimal
  simp [collapse, ha, hb]

def IsPrimeTemplate (r : V → V → Prop) : Prop :=
  ∀ M : Finset V, IsModule r M → (∃ z, z ∉ M) → ∀ a ∈ M, ∀ b ∈ M, a = b

def PrimeWeightedGood : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (t : T → T → Prop) (a : T → ℕ),
    IsOriented t → (∀ z, 0 < a z) → IsPrimeTemplate t → ¬ (∀ x, 0 < gap t a x)

theorem gap_eq_masses [Fintype V] (hr : IsOriented r) (w : V → ℕ) (x : V) :
    gap r w x = ((∑ z ∈ firstNeighbors r x, w z : ℕ) : ℤ) -
      ((∑ z ∈ secondNeighbors r x, w z : ℕ) : ℤ) := by
  classical
  have term (z : V) :
      coeff r x z * (w z : ℤ) =
        (if z ∈ firstNeighbors r x then (w z : ℤ) else 0) -
        (if z ∈ secondNeighbors r x then (w z : ℤ) else 0) := by
    have hf : z ∈ firstNeighbors r x ↔ r x z := by simp [firstNeighbors]
    by_cases h : r x z
    · have ht : ¬ Two r x z := fun ht => ht.1 h
      simp [coeff, hf, two_mem hr x z, h, ht]
    · by_cases ht : Two r x z <;> simp [coeff, hf, two_mem hr x z, h, ht]
  have select (S : Finset V) :
      (∑ z : V, if z ∈ S then (w z : ℤ) else 0) = ((∑ z ∈ S, w z : ℕ) : ℤ) := by
    have he : Finset.univ.filter (fun z => z ∈ S) = S := by ext z; simp
    rw [← Finset.sum_filter, he, Nat.cast_sum]
  simp only [gap, term, Finset.sum_sub_distrib, select]

theorem weighted_of_P [Fintype V] [Nonempty V] (hP : P)
    (hr : IsOriented r) (w : V → ℕ) (hw : ∀ z, 0 < w z) : ¬ (∀ x, 0 < gap r w x) := by
  classical
  let F (i : V) := Fin (w i)
  have fne (i : V) : Nonempty (F i) := ⟨⟨0, hw i⟩⟩
  have : Nonempty (Sigma F) := ⟨⟨Classical.arbitrary V, Classical.choice (fne _)⟩⟩
  obtain ⟨v, h⟩ := hP (Sigma F) (templateBlowup F r) (templateBlowup_oriented F hr)
  obtain ⟨hf, hs⟩ := templateBlowup_cards F r hr v
  rw [hf, hs] at h
  simp only [F, Fintype.card_fin] at h
  intro bad
  have hb := bad v.1
  rw [gap_eq_masses hr] at hb
  omega

theorem noSmaller_of_prime (H : PrimeWeightedGood) (n : ℕ) : NoSmaller n := by
  induction n with
  | zero =>
    intro T _ _ t a ltT
    exact (Nat.not_lt_zero _ ltT).elim
  | succ n ih =>
    intro T _ _ t a ltT ht hw bad
    by_cases hlt : Fintype.card T < n
    · exact ih T t a hlt ht hw bad
    have he : Fintype.card T = n := by omega
    have minimal : NoSmaller (Fintype.card T) := by rw [he]; exact ih
    have hp : IsPrimeTemplate t := fun _ hm proper =>
      minimal_module_subsingleton ht a hw bad minimal hm proper
    exact H T t a ht hw hp bad

theorem P_iff_prime_weighted : P ↔ PrimeWeightedGood := by
  constructor
  · intro h T _ _ t a ht hw _
    exact weighted_of_P h ht a hw
  · intro h T _ _ t ht
    classical
    by_contra! hbad
    have bad (x : T) : 0 < gap t (fun _ => 1) x := by
      rw [gap_eq_masses ht]
      have hlt : ((secondNeighbors t x).card : ℤ) < ((firstNeighbors t x).card : ℤ) := by
        exact_mod_cast hbad x
      simpa using sub_pos.mpr hlt
    exact noSmaller_of_prime h (Fintype.card T + 1) T t (fun _ => 1)
      (Nat.lt_succ_self _) ht (fun _ => Nat.zero_lt_one) bad

end ModuleReduction



end Problem
