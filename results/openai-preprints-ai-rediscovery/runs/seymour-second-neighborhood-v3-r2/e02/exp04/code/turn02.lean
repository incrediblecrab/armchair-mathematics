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

namespace VertexDeletion

def MinimalBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  (∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card) ∧
  ∀ (W : Type) [Fintype W] [Nonempty W], Fintype.card W < Fintype.card V →
    ∀ (s : W → W → Prop), IsOriented s →
      ∃ w, (firstNeighbors s w).card ≤ (secondNeighbors s w).card

theorem minimalBad_of_notP (h : ¬ P) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      IsOriented r ∧ MinimalBad r := by
  classical
  let B (n : ℕ) : Prop :=
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (r : V → V → Prop),
      Fintype.card V = n ∧ IsOriented r ∧
        ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card
  have hex : ∃ n, B n := by
    by_contra hn
    apply h
    intro V _ _ r hr
    by_contra! hbad
    exact hn ⟨_, V, inferInstance, inferInstance, r, rfl, hr, hbad⟩
  obtain ⟨V, fV, nV, r, hc, hr, hb⟩ := Nat.find_spec hex
  refine ⟨V, fV, nV, r, hr, hb, ?_⟩
  intro W _ _ hlt s hs
  by_contra! hall
  exact Nat.find_min hex (hc ▸ hlt) ⟨W, inferInstance, inferInstance, s, rfl, hs, hall⟩

noncomputable def lostVia {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) (Q : Finset V) : Finset V := by
  classical
  exact (secondNeighbors r v).filter (fun w => ∀ u, r v u → r u w → u ∈ Q)

theorem mem_lostVia {V : Type} [Fintype V] (r : V → V → Prop) (v w : V)
    (Q : Finset V) :
    w ∈ lostVia r v Q ↔ w ∈ secondNeighbors r v ∧ ∀ u, r v u → r u w → u ∈ Q := by
  classical
  simp only [lostVia, Finset.mem_filter]

theorem mem_first {V : Type} [Fintype V] (r : V → V → Prop) (v w : V) :
    w ∈ firstNeighbors r v ↔ r v w := by
  classical
  simp [firstNeighbors]

abbrev Kept {V : Type} (D : Finset V) := {x : V // x ∉ D}

abbrev induced {V : Type} (r : V → V → Prop) (D : Finset V) (a b : Kept D) : Prop :=
  r a.val b.val

theorem cards_after {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (D : Finset V) (v : Kept D) :
    (firstNeighbors (induced r D) v).card = (firstNeighbors r v.val \ D).card ∧
    (secondNeighbors (induced r D) v).card =
      (secondNeighbors r v.val \ (D ∪ lostVia r v.val (firstNeighbors r v.val ∩ D))).card := by
  let e : Kept D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have h₁ : (firstNeighbors (induced r D) v).map e = firstNeighbors r v.val \ D := by
    ext w
    constructor
    · intro hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_sdiff.mpr ⟨(mem_first r v.val b.val).mpr
        ((mem_first (induced r D) v b).mp hb), b.property⟩
    · intro hw
      obtain ⟨hb, hd⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_map.mpr ⟨⟨w, hd⟩, (mem_first (induced r D) v ⟨w, hd⟩).mpr
        ((mem_first r v.val w).mp hb), rfl⟩
  have h₂ : (secondNeighbors (induced r D) v).map e =
      secondNeighbors r v.val \ (D ∪ lostVia r v.val (firstNeighbors r v.val ∩ D)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨hne, hn, u, hu, hub⟩ := (template_mem_secondNeighbors _ _ _).mp hb
      refine Finset.mem_sdiff.mpr ⟨(template_mem_secondNeighbors r _ _).mpr
        ⟨fun he => hne (Subtype.ext he), hn, u.val, hu, hub⟩, ?_⟩
      intro hx
      rcases Finset.mem_union.mp hx with hd | hl
      · exact b.property hd
      · exact u.property (Finset.mem_inter.mp
          (((mem_lostVia _ _ _ _).mp hl).2 u.val hu hub)).2
    · intro hw
      obtain ⟨ht, hnot⟩ := Finset.mem_sdiff.mp hw
      have hd : w ∉ D := fun h => hnot (Finset.mem_union.mpr (Or.inl h))
      obtain ⟨hne, hn, _⟩ := (template_mem_secondNeighbors r _ _).mp ht
      have hpath : ∃ u, r v.val u ∧ r u w ∧ u ∉ D := by
        by_contra hnone
        apply hnot
        apply Finset.mem_union.mpr
        right
        apply (mem_lostVia _ _ _ _).mpr
        refine ⟨ht, fun u hu huw => Finset.mem_inter.mpr ⟨(mem_first r _ _).mpr hu, ?_⟩⟩
        by_contra huD
        exact hnone ⟨u, hu, huw, huD⟩
      obtain ⟨u, hu, huw, huD⟩ := hpath
      refine Finset.mem_map.mpr ⟨⟨w, hd⟩, (template_mem_secondNeighbors _ _ _).mpr ?_, rfl⟩
      exact ⟨fun he => hne (congrArg Subtype.val he), hn, ⟨u, huD⟩, hu, huw⟩
  exact ⟨by simpa only [Finset.card_map] using congrArg Finset.card h₁,
    by simpa only [Finset.card_map] using congrArg Finset.card h₂⟩

theorem deletion_witness {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (hr : IsOriented r) (hm : MinimalBad r) (D : Finset V)
    (hD : D.Nonempty) (hkeep : ∃ x, x ∉ D) :
    ∃ v ∉ D, (firstNeighbors r v \ D).card ≤
      (secondNeighbors r v \ (D ∪ lostVia r v (firstNeighbors r v ∩ D))).card := by
  obtain ⟨x, hx⟩ := hkeep
  letI : Nonempty (Kept D) := ⟨⟨x, hx⟩⟩
  let e : Kept D ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hlt : Fintype.card (Kept D) < Fintype.card V := by
    by_contra! h
    have heq : Finset.univ.map e = (Finset.univ : Finset V) :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h)
    obtain ⟨z, hz⟩ := hD
    have hz' : z ∈ Finset.univ.map e := heq ▸ Finset.mem_univ z
    obtain ⟨b, _, heb⟩ := Finset.mem_map.mp hz'
    rw [← heb] at hz
    exact b.property hz
  have hs : IsOriented (induced r D) :=
    ⟨fun a => hr.loopless a.val, fun {_ _} h => hr.asymmetric h⟩
  obtain ⟨v, hv⟩ := hm.2 (Kept D) hlt (induced r D) hs
  obtain ⟨h₁, h₂⟩ := cards_after r D v
  exact ⟨v.val, v.property, by rwa [h₁, h₂] at hv⟩

private theorem card_split {V : Type} [DecidableEq V] (A D : Finset V) :
    (A \ D).card + (A ∩ D).card = A.card := by
  first
  | exact Finset.card_sdiff_add_card_inter A D
  | have he : A \ (A ∩ D) = A \ D := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [← he]
    apply Finset.card_sdiff_add_card_eq_card
    exact fun z hz => (Finset.mem_inter.mp hz).1

theorem deletion_budget {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (hr : IsOriented r) (hm : MinimalBad r) (D : Finset V)
    (hD : D.Nonempty) (hkeep : ∃ x, x ∉ D) :
    ∃ v ∉ D, (firstNeighbors r v).card +
        ((secondNeighbors r v ∩ D) ∪ lostVia r v (firstNeighbors r v ∩ D)).card ≤
      (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card := by
  obtain ⟨v, hv, h⟩ := deletion_witness r hr hm D hD hkeep
  refine ⟨v, hv, ?_⟩
  have hn := card_split (firstNeighbors r v) D
  have ht := card_split (secondNeighbors r v) (D ∪ lostVia r v (firstNeighbors r v ∩ D))
  have he : secondNeighbors r v ∩ (D ∪ lostVia r v (firstNeighbors r v ∩ D)) =
      (secondNeighbors r v ∩ D) ∪ lostVia r v (firstNeighbors r v ∩ D) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union, mem_lostVia]
    tauto
  rw [he] at ht
  omega

def Closed {V : Type} [Fintype V] (r : V → V → Prop) (D : Finset V) : Prop :=
  ∀ v (Q : Finset V), Q ⊆ firstNeighbors r v → Q ⊆ D →
    (firstNeighbors r v).card + (lostVia r v Q).card ≤ (secondNeighbors r v).card + Q.card →
    v ∈ D

theorem closed_eq_univ {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hm : MinimalBad r) (D : Finset V)
    (hD : D.Nonempty) (hc : Closed r D) : D = Finset.univ := by
  classical
  ext x
  simp only [Finset.mem_univ, iff_true]
  by_contra hx
  obtain ⟨v, hv, h⟩ := deletion_budget r hr hm D hD ⟨x, hx⟩
  have sub : lostVia r v (firstNeighbors r v ∩ D) ⊆
      (secondNeighbors r v ∩ D) ∪ lostVia r v (firstNeighbors r v ∩ D) :=
    fun z hz => Finset.mem_union.mpr (Or.inr hz)
  have := Finset.card_le_card sub
  exact hv (hc v (firstNeighbors r v ∩ D) (fun z hz => (Finset.mem_inter.mp hz).1)
    (fun z hz => (Finset.mem_inter.mp hz).2) (by omega))

theorem singleton_cover {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hm : MinimalBad r) (x : V) :
    ∃ v, r v x ∧ (firstNeighbors r v).card = (secondNeighbors r v).card + 1 ∧
      lostVia r v {x} = ∅ := by
  classical
  have hbad := hm.1 x
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (firstNeighbors r x).card by omega)
  have hyx : y ≠ x := by
    rintro rfl
    exact hr.loopless _ ((mem_first r _ _).mp hy)
  obtain ⟨v, _, h⟩ := deletion_budget r hr hm {x} ⟨x, by simp⟩ ⟨y, by simpa using hyx⟩
  have hs : firstNeighbors r v ∩ {x} ⊆ {x} := fun z hz => (Finset.mem_inter.mp hz).2
  have hb := hm.1 v
  have he : firstNeighbors r v ∩ {x} = {x} :=
    Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_singleton]; omega)
  rw [he, Finset.card_singleton] at h
  have hx : x ∈ firstNeighbors r v ∩ {x} := by rw [he]; simp
  have sub : lostVia r v {x} ⊆ (secondNeighbors r v ∩ {x}) ∪ lostVia r v {x} :=
    fun z hz => Finset.mem_union.mpr (Or.inr hz)
  have := Finset.card_le_card sub
  exact ⟨v, (mem_first r _ _).mp (Finset.mem_inter.mp hx).1, by omega,
    Finset.card_eq_zero.mp (by omega)⟩

end VertexDeletion



end Problem
