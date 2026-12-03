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

noncomputable def cxBit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem cxMono {p q : Prop} (h : p → q) : cxBit p ≤ cxBit q := by
  classical
  by_cases hp : p
  · simp [cxBit, hp, h hp]
  · simp [cxBit, hp]

def cxTwin {V : Type} (r : V → V → Prop) (x y : V) : Prop :=
  (∀ t, r x t ↔ r y t) ∧ (∀ t, r t x ↔ r t y)

private theorem cxSym {V : Type} (r : V → V → Prop) (x y : V) :
    cxTwin r x y ↔ cxTwin r y x := by
  constructor <;> intro h <;> exact ⟨fun t => (h.1 t).symm, fun t => (h.2 t).symm⟩

private theorem cxDiag {V : Type} (r : V → V → Prop) (x : V) :
    cxBit (cxTwin r x x) = 1 := by
  have h : cxTwin r x x := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  simp [cxBit, h]

noncomputable def cxSize {V : Type} [Fintype V] (r : V → V → Prop) (x : V) : ℕ :=
  ∑ y, cxBit (cxTwin r x y)

noncomputable def cxScore {V : Type} [Fintype V] (r : V → V → Prop) : ℕ :=
  ∑ x, cxSize r x

noncomputable def cxArcs {V : Type} [Fintype V] (r : V → V → Prop) : ℕ :=
  ∑ x, ∑ y, cxBit (r x y)

noncomputable def cxDeg {V : Type} [Fintype V] (r : V → V → Prop) (x : V) : ℕ :=
  ∑ y, (cxBit (r x y) + cxBit (r y x))

def cxBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

def cxOptimal {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ q : V → V → Prop, IsOriented q → cxBad q →
    cxArcs r < cxArcs q ∨ (cxArcs r = cxArcs q ∧ cxScore q ≤ cxScore r)

noncomputable def cxMove {V : Type} (z u x : V) : V := by
  classical
  exact if x = z then u else x

def cxClone {V : Type} (r : V → V → Prop) (z u x y : V) : Prop :=
  r (cxMove z u x) (cxMove z u y)

private theorem cxSplit {V : Type} [Fintype V] [DecidableEq V] (z : V) (f : V → ℕ) :
    (∑ i, f i) = (∑ i ∈ Finset.univ.erase z, f i) + f z :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ z)).symm

private theorem cxSquare {V : Type} [Fintype V] [DecidableEq V]
    (z : V) (f : V → V → ℕ) :
    (∑ i, ∑ j, f i j) =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, f i j) +
      (∑ i ∈ Finset.univ.erase z, (f z i + f i z)) + f z z := by
  have row (i : V) := cxSplit z (f i)
  rw [cxSplit z (fun x => ∑ j, f x j)]
  simp_rw [row]
  simp only [Finset.sum_add_distrib]
  omega

private theorem cxArcId {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (z : V) :
    cxArcs r = (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (r i j)) +
      cxDeg r z := by
  have hz : cxBit (r z z) = 0 := by simp [cxBit, hr.loopless]
  unfold cxArcs cxDeg
  rw [cxSquare z (fun i j => cxBit (r i j)), cxSplit z (fun i => cxBit (r z i) + cxBit (r i z))]
  simp only [hz, Nat.add_zero]

private theorem cxScoreId {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (z : V) :
    cxScore r + 1 =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (cxTwin r i j)) +
      2 * cxSize r z := by
  have hs (i : V) : cxBit (cxTwin r i z) = cxBit (cxTwin r z i) :=
    congrArg cxBit (propext (cxSym r i z))
  unfold cxScore cxSize
  rw [cxSquare z (fun i j => cxBit (cxTwin r i j)), cxSplit z (fun i => cxBit (cxTwin r z i))]
  simp only [hs, Finset.sum_add_distrib, cxDiag]
  omega

theorem cx_exchange_potential {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (ho : cxOptimal r) (z u : V)
    (hb : cxBad (cxClone r z u)) (hn : ¬ cxTwin r z u) :
    cxDeg r z < cxDeg r u ∨
      (cxDeg r z = cxDeg r u ∧ ¬ r z u ∧ ¬ r u z ∧ cxSize r u < cxSize r z) := by
  classical
  let B := Finset.univ.erase z
  let m := cxMove z u
  let q := cxClone r z u
  have mz : m z = u := by simp [m, cxMove]
  have keep (i : V) (hi : i ∈ B) : m i = i := by
    have h : i ≠ z := (Finset.mem_erase.mp hi).1
    simp [m, cxMove, h]
  have hqo : IsOriented q :=
    ⟨fun i => hr.loopless (m i), fun {_ _} h => hr.asymmetric h⟩
  have same (i j : V) (hi : i ∈ B) (hj : j ∈ B) : q i j = r i j := by
    change r (m i) (m j) = _
    rw [keep i hi, keep j hj]
  have hinner :
      (∑ i ∈ B, ∑ j ∈ B, cxBit (q i j)) = ∑ i ∈ B, ∑ j ∈ B, cxBit (r i j) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
      congrArg cxBit (same i j hi hj)
  have aq := cxArcId q hqo z
  have ar := cxArcId r hr z
  have arc : cxArcs q + cxDeg r z = cxArcs r + cxDeg q z := by
    rw [aq, ar, show (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (q i j)) =
      (∑ i ∈ Finset.univ.erase z, ∑ j ∈ Finset.univ.erase z, cxBit (r i j)) from hinner]
    omega
  have dkeep :
      (∑ i ∈ B, (cxBit (q z i) + cxBit (q i z))) =
      ∑ i ∈ B, (cxBit (r u i) + cxBit (r i u)) := by
    apply Finset.sum_congr rfl
    intro i hi
    change cxBit (r (m z) (m i)) + cxBit (r (m i) (m z)) = _
    rw [mz, keep i hi]
  have deg : cxDeg q z + cxBit (r u z) + cxBit (r z u) = cxDeg r u := by
    have hzz : cxBit (q z z) = 0 := by simp [cxBit, hqo.loopless]
    unfold cxDeg
    rw [cxSplit z (fun i => cxBit (q z i) + cxBit (q i z)),
      cxSplit z (fun i => cxBit (r u i) + cxBit (r i u))]
    change ((∑ i ∈ B, (cxBit (q z i) + cxBit (q i z))) + _) + _ + _ =
      (∑ i ∈ B, (cxBit (r u i) + cxBit (r i u))) + _
    rw [dkeep, hzz]
    omega
  have e := ho q hqo hb
  have hle : cxArcs r ≤ cxArcs q := e.elim Nat.le_of_lt (fun h => h.1.le)
  by_cases lt : cxDeg r z < cxDeg r u
  · exact Or.inl lt
  have he : cxDeg r z = cxDeg r u := by omega
  have es : cxScore q ≤ cxScore r := by rcases e with h | h <;> omega
  have nzu : ¬ r z u := by
    intro h
    have hh : cxBit (r z u) = 1 := by simp [cxBit, h]
    omega
  have nuz : ¬ r u z := by
    intro h
    have hh : cxBit (r u z) = 1 := by simp [cxBit, h]
    omega
  refine Or.inr ⟨he, nzu, nuz, ?_⟩
  have lift (i j : V) (h : cxTwin r (m i) (m j)) : cxTwin q i j :=
    ⟨fun t => h.1 (m t), fun t => h.2 (m t)⟩
  have ins :
      (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin r i j)) ≤
      ∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin q i j) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    exact cxMono fun h => lift i j (by simpa only [keep i hi, keep j hj] using h)
  have col : (∑ j ∈ B, cxBit (cxTwin r u j)) ≤ ∑ j ∈ B, cxBit (cxTwin q z j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact cxMono fun h => lift z j (by simpa only [mz, keep j hj] using h)
  have hnot : ¬ cxTwin r u z := fun h => hn ((cxSym r u z).mp h)
  have hz : cxBit (cxTwin r u z) = 0 := by simp [cxBit, hnot]
  have sz : cxSize r u + 1 ≤ cxSize q z := by
    unfold cxSize
    rw [cxSplit z (fun j => cxBit (cxTwin r u j)), cxSplit z (fun j => cxBit (cxTwin q z j)),
      hz, cxDiag]
    change ((∑ j ∈ B, cxBit (cxTwin r u j)) + 0) + 1 ≤ (∑ j ∈ B, cxBit (cxTwin q z j)) + 1
    omega
  have sr := cxScoreId r z
  have sq := cxScoreId q z
  change cxScore r + 1 = (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin r i j)) + 2 * cxSize r z at sr
  change cxScore q + 1 = (∑ i ∈ B, ∑ j ∈ B, cxBit (cxTwin q i j)) + 2 * cxSize q z at sq
  omega

theorem cx_no_exchange_cycle {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (ho : cxOptimal r) (x : V) :
    ¬ Relation.TransGen (fun z u => cxBad (cxClone r z u) ∧ ¬ cxTwin r z u) x x := by
  have path {a b : V}
      (h : Relation.TransGen (fun z u => cxBad (cxClone r z u) ∧ ¬ cxTwin r z u) a b) :
      cxDeg r a < cxDeg r b ∨ (cxDeg r a = cxDeg r b ∧ cxSize r b < cxSize r a) := by
    induction h with
    | single e =>
      have hh := cx_exchange_potential r hr ho _ _ e.1 e.2
      rcases hh with hh | ⟨hd, _, _, hs⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hd, hs⟩
    | tail _ e ih =>
      have hh := cx_exchange_potential r hr ho _ _ e.1 e.2
      rcases hh with hh | ⟨hd, _, _, hs⟩ <;> rcases ih with ih | ⟨ie, is⟩ <;> omega
  intro h
  have := path h
  omega



end Problem
