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

def gapOneDrop {V : Type} (r : V → V → Prop) (a c : V) (i j : V) : Prop :=
  r i j ∧ ¬ (i = a ∧ j = c)

def gapOneThin {V : Type} (r : V → V → Prop) (A : Finset V) (x : V) : Prop :=
  ∃! y, y ∈ A ∧ r x y

private theorem gapOneMem {V : Type} [Fintype V] (r : V → V → Prop) (x y : V) :
    y ∈ firstNeighbors r x ↔ r x y := by
  classical
  simp [firstNeighbors]

private theorem gapOneChildLoc {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) {v x w : V} (hx : x ∈ firstNeighbors r v) (e : r x w) :
    w ∈ firstNeighbors r v ∨ w ∈ secondNeighbors r v := by
  classical
  by_cases hw : w ∈ firstNeighbors r v
  · exact Or.inl hw
  · have evx := (gapOneMem r v x).mp hx
    refine Or.inr ((template_mem_secondNeighbors r v w).mpr
      ⟨?_, fun ew => hw ((gapOneMem r v w).mpr ew), x, evx, e⟩)
    rintro rfl
    exact hr.asymmetric evx e

theorem thin_path_preserves_badness_on_deletion {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hbad : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card)
    (v : V) (hdeg : ∀ x ∈ firstNeighbors r v,
      (secondNeighbors r v).card < (firstNeighbors r x).card)
    {a c z : V} (ha : a ∈ firstNeighbors r v) (hc : c ∈ firstNeighbors r v)
    (hz : z ∈ firstNeighbors r v) (hac : r a c) (hcz : r c z)
    (ta : gapOneThin r (firstNeighbors r v) a)
    (tc : gapOneThin r (firstNeighbors r v) c)
    (tz : gapOneThin r (firstNeighbors r v) z) :
    ∀ x, (secondNeighbors (gapOneDrop r a c) x).card <
      (firstNeighbors (gapOneDrop r a c) x).card := by
  classical
  let A := firstNeighbors r v
  let B := secondNeighbors r v
  let d := gapOneDrop r a c
  have eqrow {x y : V} (hx : x ∈ A) (hy : y ∈ A) (exy : r x y)
      (thin : gapOneThin r A x) : firstNeighbors r x = insert y B := by
    obtain ⟨j, _, unique⟩ := thin
    have sub : firstNeighbors r x ⊆ insert y B := by
      intro w hw
      have e := (gapOneMem r x w).mp hw
      rcases gapOneChildLoc hr hx e with h | h
      · exact Finset.mem_insert.mpr (Or.inl
          ((unique w ⟨h, e⟩).trans (unique y ⟨hy, exy⟩).symm))
      · exact Finset.mem_insert.mpr (Or.inr h)
    apply Finset.eq_of_subset_of_card_le sub
    have cap := Finset.card_insert_le y B
    have lb : B.card < (firstNeighbors r x).card := hdeg x hx
    omega
  have full {x : V} (hx : x ∈ A) (thin : gapOneThin r A x) :
      ∀ b ∈ B, r x b := by
    obtain ⟨y, hy, e⟩ := thin.exists
    have row := eqrow hx hy e thin
    intro b hb
    apply (gapOneMem r x b).mp
    rw [row]
    exact Finset.mem_insert_of_mem hb
  have ra := eqrow ha hc hac ta
  have never {w : V} (fw : ∀ b ∈ B, r w b) : ¬ ∃ u, d a u ∧ d u w := by
    rintro ⟨u, au, uw⟩
    have hu := (gapOneMem r a u).mpr au.1
    rw [ra] at hu
    have ub := (Finset.mem_insert.mp hu).resolve_left (fun h => au.2 ⟨rfl, h⟩)
    exact hr.asymmetric (fw u ub) uw.1
  have znc : z ≠ c := by
    rintro rfl
    exact hr.loopless _ hcz
  have znb : z ∉ B := fun h =>
    ((template_mem_secondNeighbors r v z).mp h).2.1 ((gapOneMem r v z).mp hz)
  have zs : z ∈ secondNeighbors r a := by
    apply (template_mem_secondNeighbors r a z).mpr
    refine ⟨?_, ?_, c, hac, hcz⟩
    · rintro rfl
      exact hr.asymmetric hac hcz
    · intro e
      have h := (gapOneMem r a z).mpr e
      rw [ra] at h
      exact (Finset.mem_insert.mp h).elim znc znb
  have suba : secondNeighbors d a ⊆ (secondNeighbors r a).erase z := by
    intro w hw
    obtain ⟨wne, no, path⟩ := (template_mem_secondNeighbors d a w).mp hw
    have wc : w ≠ c := fun eq => never (full hc tc) (eq ▸ path)
    have wz : w ≠ z := fun eq => never (full hz tz) (eq ▸ path)
    refine Finset.mem_erase.mpr ⟨wz, (template_mem_secondNeighbors r a w).mpr
      ⟨wne, fun h => no ⟨h, fun p => wc p.2⟩, ?_⟩⟩
    obtain ⟨u, p, q⟩ := path
    exact ⟨u, p.1, q.1⟩
  change ∀ x, (secondNeighbors d x).card < (firstNeighbors d x).card
  intro x
  by_cases ex : x = a
  · subst x
    have row : firstNeighbors d a = (firstNeighbors r a).erase c := by
      ext j
      simp only [gapOneMem, Finset.mem_erase, d, gapOneDrop, true_and, eq_self]
      exact and_comm
    have upper := Finset.card_le_card suba
    rw [Finset.card_erase_of_mem zs] at upper
    rw [row, Finset.card_erase_of_mem ((gapOneMem r a c).mpr hac)]
    have pos := Finset.card_pos.mpr (show (secondNeighbors r a).Nonempty from ⟨z, zs⟩)
    have := hbad a
    omega
  · have keep (j : V) : d x j ↔ r x j :=
      ⟨fun h => h.1, fun h => ⟨h, fun p => ex p.1⟩⟩
    have row : firstNeighbors d x = firstNeighbors r x := by
      ext j
      exact (gapOneMem d x j).trans ((keep j).trans (gapOneMem r x j).symm)
    have sub : secondNeighbors d x ⊆ secondNeighbors r x := by
      intro w hw
      obtain ⟨hne, hn, u, p, q⟩ := (template_mem_secondNeighbors d x w).mp hw
      exact (template_mem_secondNeighbors r x w).mpr
        ⟨hne, fun e => hn ((keep w).mpr e), u, p.1, q.1⟩
    rw [row]
    exact lt_of_le_of_lt (Finset.card_le_card sub) (hbad x)

theorem gap_one_internal_fork_within_two {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hbad : ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card)
    (hdel : ∀ i j, r i j → ∃ x, (firstNeighbors (gapOneDrop r i j) x).card ≤
      (secondNeighbors (gapOneDrop r i j) x).card)
    (v : V) (hb : (secondNeighbors r v).card = 5)
    (a : V) (ha : a ∈ firstNeighbors r v) :
    ∃ b ∈ firstNeighbors r v,
      (b = a ∨ r a b ∨ ∃ c ∈ firstNeighbors r v, r a c ∧ r c b) ∧
      ∃ y ∈ firstNeighbors r v, ∃ z ∈ firstNeighbors r v, r b y ∧ r b z ∧ y ≠ z := by
  classical
  let A := firstNeighbors r v
  let fork (x : V) := ∃ y ∈ A, ∃ z ∈ A, r x y ∧ r x z ∧ y ≠ z
  have deg (x : V) (_ : x ∈ A) :
      (secondNeighbors r v).card < (firstNeighbors r x).card := by
    have := hmin x
    omega
  have child (x : V) (hx : x ∈ A) : ∃ y ∈ A, r x y := by
    by_contra no
    have sub : firstNeighbors r x ⊆ secondNeighbors r v := by
      intro j hj
      have e := (gapOneMem r x j).mp hj
      exact (gapOneChildLoc hr hx e).resolve_left (fun h => no ⟨j, h, e⟩)
    exact (not_le_of_gt (deg x hx)) (Finset.card_le_card sub)
  have thin {x y : V} (hy : y ∈ A) (e : r x y) (no : ¬ fork x) :
      gapOneThin r A x := by
    refine ⟨y, ⟨hy, e⟩, ?_⟩
    intro z hz
    by_contra ne
    exact no ⟨z, hz.1, y, hy, hz.2, e, ne⟩
  by_cases fa : fork a
  · exact ⟨a, ha, Or.inl rfl, fa⟩
  obtain ⟨c, hc, hac⟩ := child a ha
  by_cases fc : fork c
  · exact ⟨c, hc, Or.inr (Or.inl hac), fc⟩
  obtain ⟨z, hz, hcz⟩ := child c hc
  refine ⟨z, hz, Or.inr (Or.inr ⟨c, hc, hac, hcz⟩), ?_⟩
  by_contra fz
  obtain ⟨w, hw, hzw⟩ := child z hz
  obtain ⟨x, good⟩ := hdel a c hac
  exact (not_le_of_gt (thin_path_preserves_badness_on_deletion r hr hbad v deg
    ha hc hz hac hcz (thin hc hac fa) (thin hz hcz fc) (thin hw hzw fz) x)) good



end Problem
