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

noncomputable def exBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem exBit_mono {p q : Prop} (h : p → q) : exBit p ≤ exBit q := by
  classical
  by_cases hp : p
  · simp [exBit, hp, h hp]
  · simp [exBit, hp]

def exTwin {W : Type} (r : W → W → Prop) (x y : W) : Prop :=
  (∀ t, r x t ↔ r y t) ∧ (∀ t, r t x ↔ r t y)

private theorem exTwin_refl {W : Type} (r : W → W → Prop) (x : W) :
    exTwin r x x := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private theorem exTwin_comm {W : Type} (r : W → W → Prop) (x y : W) :
    exTwin r x y ↔ exTwin r y x := by
  constructor <;> intro h <;> exact ⟨fun t => (h.1 t).symm, fun t => (h.2 t).symm⟩

noncomputable def exClass {W : Type} [Fintype W] (r : W → W → Prop) (x : W) : ℕ :=
  ∑ y, exBit (exTwin r x y)

noncomputable def exScore {W : Type} [Fintype W] (r : W → W → Prop) : ℕ :=
  ∑ x, exClass r x

noncomputable def exArcs {W : Type} [Fintype W] (r : W → W → Prop) : ℕ :=
  ∑ x, ∑ y, exBit (r x y)

noncomputable def exDegree {W : Type} [Fintype W] (r : W → W → Prop) (x : W) : ℕ :=
  ∑ y, (exBit (r x y) + exBit (r y x))

def exBad {W : Type} [Fintype W] (r : W → W → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

def exBase {V : Type} (r : Option V → Option V → Prop) (x y : V) : Prop :=
  r (some x) (some y)

def exClone {V : Type} (r : Option V → Option V → Prop) (u : V)
    (x y : Option V) : Prop :=
  exBase r (x.getD u) (y.getD u)

private theorem exClone_oriented {V : Type} {r : Option V → Option V → Prop}
    (hr : IsOriented r) (u : V) : IsOriented (exClone r u) :=
  ⟨fun x => hr.loopless (some (x.getD u)), fun {_ _} h => hr.asymmetric h⟩

private theorem exArcs_split {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) :
    exArcs r = exArcs (exBase r) + exDegree r none := by
  have h : exBit (r none none) = 0 := by simp [exBit, hr.loopless]
  simp only [exArcs, exDegree, exBase, Fintype.sum_option, Finset.sum_add_distrib, h]
  omega

private theorem exClone_degree {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) (u : V) :
    exDegree (exClone r u) none = exDegree (exBase r) u := by
  have h : exBit (exBase r u u) = 0 := by simp [exBase, exBit, hr.loopless]
  simp only [exDegree, Fintype.sum_option, exClone, Option.getD, h, Nat.zero_add,
    Nat.add_zero] <;> rfl

theorem exchange_degree_needed {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (hr : IsOriented r) (u : V) (hm : exArcs r ≤ exArcs (exClone r u)) :
    exDegree r none ≤ exDegree (exBase r) u := by
  rw [exArcs_split r hr, exArcs_split _ (exClone_oriented hr u), exClone_degree r hr u] at hm
  change exArcs (exBase r) + exDegree r none ≤
    exArcs (exBase r) + exDegree (exBase r) u at hm
  omega

private theorem exDegree_some {V : Type} [Fintype V] (r : Option V → Option V → Prop)
    (u : V) :
    exDegree r (some u) = exDegree (exBase r) u +
      exBit (r (some u) none) + exBit (r none (some u)) := by
  simp only [exDegree, exBase, Fintype.sum_option]
  omega

private noncomputable def exInner {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) : ℕ :=
  ∑ x : V, ∑ y : V, exBit (exTwin r (some x) (some y))

private theorem exScore_split {V : Type} [Fintype V] (r : Option V → Option V → Prop) :
    exScore r + 1 = exInner r + 2 * exClass r none := by
  have h (x : V) : exBit (exTwin r (some x) none) = exBit (exTwin r none (some x)) :=
    congrArg exBit (propext (exTwin_comm r _ _))
  have hone : exBit (exTwin r none none) = 1 := by simp [exBit, exTwin_refl]
  simp only [exScore, exClass, exInner, Fintype.sum_option, Finset.sum_add_distrib, h, hone]
  omega

theorem extremal_exchange_iff_twin {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r)
    (hopt : ∀ q : Option V → Option V → Prop, IsOriented q → exBad q →
      exArcs r < exArcs q ∨ (exArcs r = exArcs q ∧ exScore q ≤ exScore r))
    (hmax : ∀ x, exDegree r x ≤ exDegree r none)
    (hsmall : ∀ x, exDegree r x = exDegree r none → exClass r none ≤ exClass r x)
    (u : V) : exBad (exClone r u) ↔ exTwin r none (some u) := by
  let q := exClone r u
  change exBad q ↔ _
  constructor
  · intro hq
    have ho := hopt q (exClone_oriented hr u) hq
    have hm : exArcs r ≤ exArcs q := ho.elim Nat.le_of_lt (fun h => h.1.le)
    have hd := exchange_degree_needed r hr u hm
    have hs := exDegree_some r u
    have hx := hmax (some u)
    have he : exDegree (exBase r) u = exDegree r none := by omega
    have hc := hsmall (some u) (by omega)
    have hcount : exArcs r = exArcs q := by
      rw [exArcs_split r hr, exArcs_split q (exClone_oriented hr u)]
      change exArcs (exBase r) + exDegree r none =
        exArcs (exBase r) + exDegree (exClone r u) none
      rw [exClone_degree r hr u, he]
    have hscore : exScore q ≤ exScore r := by
      rcases ho with h | h
      · omega
      · exact h.2
    by_contra hn
    have lift {x y : V} (h : exTwin r (some x) (some y)) :
        exTwin q (some x) (some y) :=
      ⟨fun t => h.1 (some (t.getD u)), fun t => h.2 (some (t.getD u))⟩
    have hi : exInner r ≤ exInner q :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => exBit_mono lift
    have hsu : (∑ y : V, exBit (exTwin r (some u) (some y))) ≤
        ∑ y : V, exBit (exTwin q none (some y)) := by
      apply Finset.sum_le_sum
      intro y _
      apply exBit_mono
      intro h
      exact lift h
    have hzero : exBit (exTwin r (some u) none) = 0 := by
      have hh : ¬ exTwin r (some u) none := fun h => hn ((exTwin_comm r _ _).mp h)
      simp [exBit, hh]
    have hone : exBit (exTwin q none none) = 1 := by simp [exBit, exTwin_refl]
    have hgain : exClass r (some u) + 1 ≤ exClass q none := by
      simp only [exClass, Fintype.sum_option, hzero, hone]
      omega
    have h1 := exScore_split r
    have h2 := exScore_split q
    omega
  · intro h
    have htw (x : Option V) : exTwin r (some (x.getD u)) x := by
      cases x with
      | none => exact (exTwin_comm r _ _).mp h
      | some a => exact exTwin_refl r (some a)
    have he : q = r := by
      funext x y
      exact propext (((htw x).1 _).trans ((htw y).2 x))
    rwa [he]

private theorem exSum_mem {W : Type} [Fintype W] (s : Finset W) :
    (∑ x : W, exBit (x ∈ s)) = s.card := by
  classical
  have he : Finset.univ.filter (fun x => x ∈ s) = s := by ext x; simp
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => x ∈ s), (1 : ℕ) := by
      simp only [Finset.sum_filter, exBit] <;> apply Finset.sum_congr rfl <;>
        intro x hx <;> by_cases h : x ∈ s <;> simp [h]
    _ = _ := by rw [he]; simp

private theorem exPull_card {V : Type} [Fintype V] (u : V)
    (s : Finset (Option V)) (a : Finset V) (h : ∀ b, b ∈ s ↔ b.getD u ∈ a) :
    s.card = a.card + exBit (u ∈ a) := by
  calc
    _ = ∑ x : Option V, exBit (x.getD u ∈ a) := by
      rw [← exSum_mem s]
      exact Finset.sum_congr rfl (fun x _ => congrArg exBit (propext (h x)))
    _ = _ := by
      rw [Fintype.sum_option, ← exSum_mem a] <;> first | rfl | apply Nat.add_comm

private theorem exClone_second {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (u : V) (a b : Option V) :
    b ∈ secondNeighbors (exClone r u) a ↔
    b.getD u ∈ secondNeighbors (exBase r) (a.getD u) := by
  rw [template_mem_secondNeighbors, template_mem_secondNeighbors]
  constructor
  · rintro ⟨_, hn, t, hat, htb⟩
    refine ⟨?_, hn, t.getD u, hat, htb⟩
    intro he
    change r (some (t.getD u)) (some (b.getD u)) at htb
    rw [he] at htb
    exact hr.asymmetric hat htb
  · rintro ⟨hne, hn, t, hat, htb⟩
    exact ⟨fun h => hne (congrArg (fun x : Option V => x.getD u) h), hn, some t, hat, htb⟩

private theorem exClone_cards {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (u : V) (a : Option V) :
    (firstNeighbors (exClone r u) a).card =
      (firstNeighbors (exBase r) (a.getD u)).card +
        exBit (u ∈ firstNeighbors (exBase r) (a.getD u)) ∧
    (secondNeighbors (exClone r u) a).card =
      (secondNeighbors (exBase r) (a.getD u)).card +
        exBit (u ∈ secondNeighbors (exBase r) (a.getD u)) := by
  exact ⟨exPull_card u _ _ (fun b => by simp [firstNeighbors, exClone]),
    exPull_card u _ _ (exClone_second r hr u a)⟩

theorem exchange_delete_nonneg {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hb : exBad r) (x : V) :
    (secondNeighbors (exBase r) x).card ≤ (firstNeighbors (exBase r) x).card := by
  let e : V ↪ Option V := ⟨some, fun _ _ h => Option.some.inj h⟩
  have sub : (secondNeighbors (exBase r) x).map e ⊆ secondNeighbors r (some x) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hn, ha, t, ht, htz⟩ := (template_mem_secondNeighbors _ _ _).mp hz
    exact (template_mem_secondNeighbors _ _ _).mpr
      ⟨fun h => hn (Option.some.inj h), ha, some t, ht, htz⟩
  have hl := Finset.card_le_card sub
  rw [Finset.card_map] at hl
  have hf : (firstNeighbors r (some x)).card =
      (firstNeighbors (exBase r) x).card + exBit (none ∈ firstNeighbors r (some x)) := by
    rw [← exSum_mem (firstNeighbors r (some x)), Fintype.sum_option,
      ← exSum_mem (firstNeighbors (exBase r) x)]
    have he (y : V) : exBit (some y ∈ firstNeighbors r (some x)) =
        exBit (y ∈ firstNeighbors (exBase r) x) := by simp [exBase, firstNeighbors]
    simp only [he]
    omega
  have hbit : exBit (none ∈ firstNeighbors r (some x)) ≤ 1 := by
    classical
    unfold exBit
    split <;> decide
  have hbad := hb (some x)
  omega

def exTests {V : Type} [Fintype V] (s : V → V → Prop) (u : V) : Prop :=
  (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card → s x u) ∧
  (∀ x, (firstNeighbors s x).card = (secondNeighbors s x).card + 1 →
    u ∉ secondNeighbors s x)

theorem exchange_repair_test {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r) (u : V) :
    exBad (exClone r u) ↔ exTests (exBase r) u := by
  let F := firstNeighbors (exBase r)
  let S := secondNeighbors (exBase r)
  have cal (a : Option V) :
      (secondNeighbors (exClone r u) a).card < (firstNeighbors (exClone r u) a).card ↔
      (S (a.getD u)).card + exBit (u ∈ S (a.getD u)) <
      (F (a.getD u)).card + exBit (u ∈ F (a.getD u)) := by
    obtain ⟨hf, hs⟩ := exClone_cards r hr u a
    rw [hf, hs]
  have proj : exBad (exClone r u) ↔ ∀ x, (S x).card + exBit (u ∈ S x) <
      (F x).card + exBit (u ∈ F x) :=
    ⟨fun h x => (cal (some x)).mp (h _), fun h a => (cal a).mpr (h _)⟩
  have fm (x : V) : u ∈ F x ↔ exBase r x u := by simp [F, firstNeighbors]
  have sm (x : V) (hs : u ∈ S x) : u ∉ F x :=
    fun hf => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 ((fm x).mp hf)
  rw [proj]
  change _ ↔ (∀ x, (F x).card = (S x).card → exBase r x u) ∧
    (∀ x, (F x).card = (S x).card + 1 → u ∉ S x)
  constructor
  · intro h
    constructor
    · intro x he
      apply (fm x).mp
      by_contra hn
      have hh := h x
      simp only [exBit, if_neg hn, Nat.add_zero] at hh
      omega
    · intro x he hs
      have hn := sm x hs
      have hh := h x
      simp [exBit, hs, hn] at hh
      omega
  · rintro ⟨h0, h1⟩ x
    have hl := exchange_delete_nonneg r hb x
    change (S x).card ≤ (F x).card at hl
    by_cases hf : u ∈ F x
    · have hs : u ∉ S x := fun h => sm x h hf
      simp [exBit, hf, hs] <;> omega
    · have hh0 : (F x).card ≠ (S x).card := fun he => hf ((fm x).mpr (h0 x he))
      by_cases hs : u ∈ S x
      · have hh1 : (F x).card ≠ (S x).card + 1 := fun he => h1 x he hs
        simp [exBit, hf, hs] <;> omega
      · simp [exBit, hf, hs] <;> omega

theorem extremal_rejection_test {V : Type} [Fintype V]
    (r : Option V → Option V → Prop) (hr : IsOriented r) (hb : exBad r)
    (hopt : ∀ q : Option V → Option V → Prop, IsOriented q → exBad q →
      exArcs r < exArcs q ∨ (exArcs r = exArcs q ∧ exScore q ≤ exScore r))
    (hmax : ∀ x, exDegree r x ≤ exDegree r none)
    (hsmall : ∀ x, exDegree r x = exDegree r none → exClass r none ≤ exClass r x)
    (u : V) : exTests (exBase r) u ↔ exTwin r none (some u) :=
  (exchange_repair_test r hr hb u).symm.trans
    (extremal_exchange_iff_twin r hr hb hopt hmax hsmall u)



end Problem
