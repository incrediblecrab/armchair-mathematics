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

-- from e02/library/l00
theorem tight_internal_rejection {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V) (k : ℕ) (hk : 0 < k)
    (hmin : ∀ x, (firstNeighbors r v).card ≤ (firstNeighbors r x).card)
    (hgap : (secondNeighbors r v).card + k = (firstNeighbors r v).card)
    (hexp : ∀ x (U : Finset V), U ⊆ firstNeighbors r x →
      U.card < (firstNeighbors r x).card →
      U.card ≤ ((U.biUnion (firstNeighbors r)) \ U).card) :
    let A := firstNeighbors r v
    let B := secondNeighbors r v
    let D := fun x => firstNeighbors r x ∩ A
    let L := A.filter (fun x => (D x).card = k)
    let T := fun x => ((D x).biUnion D) \ D x
    ∀ t ∈ L, k + (D t \ L).card ≤ (T t ∩ L).card →
      (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  intro A B D L T t ht htest
  change B.card + k = A.card at hgap
  change ∀ x, A.card ≤ (firstNeighbors r x).card at hmin
  have nm (x z : V) : z ∈ firstNeighbors r x ↔ r x z := by
    simp [firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z)
      (hn : z ∉ firstNeighbors r x) : z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun e => hn ((nm x z).2 e), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have tight {i : V} (hi : i ∈ L) : firstNeighbors r i = D i ∪ B := by
    have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
    have hiD : (D i).card = k := (Finset.mem_filter.mp hi).2
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases h : z ∈ A
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (path ((nm v i).1 hiA) ((nm i z).1 hz) h))
    · calc
        (D i ∪ B).card ≤ (D i).card + B.card := Finset.card_union_le _ _
        _ = A.card := by omega
        _ ≤ _ := hmin i
  have covers {i : V} (hi : i ∈ L) : B ⊆ firstNeighbors r i := by
    intro b hb
    rw [tight hi]
    exact Finset.mem_union.mpr (.inr hb)
  let E := (B.biUnion (firstNeighbors r)) \ B
  have hdeg := hmin t
  have hE : B.card ≤ E.card := hexp t B (covers ht) (by omega)
  have avoids {z : V} (hz : z ∈ E) (hl : z ∈ L) : False := by
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hz).1
    exact hr.asymmetric ((nm z b).1 (covers hl hb)) ((nm b z).1 hbz)
  have split : E ⊆ (E \ D t) ∪ (D t \ L) := by
    intro z hz
    by_cases h : z ∈ D t
    · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨h, avoids hz⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_sdiff.mpr ⟨hz, h⟩))
  have loss := (Finset.card_le_card split).trans (Finset.card_union_le _ _)
  have extSub : E \ D t ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨he, hnD⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hu, hnB⟩ := Finset.mem_sdiff.mp he
    obtain ⟨b, hb, hbz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t b).1 (covers ht hb)) ((nm b z).1 hbz)
    rw [tight ht]
    exact fun h => (Finset.mem_union.mp h).elim hnD hnB
  have intSub : T t ∩ L ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨hi, hl⟩ := Finset.mem_inter.mp hz
    obtain ⟨hu, hnD⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨u, htu, huz⟩ := Finset.mem_biUnion.mp hu
    apply path ((nm t u).1 (Finset.mem_inter.mp htu).1)
      ((nm u z).1 (Finset.mem_inter.mp huz).1)
    exact fun h => hnD (Finset.mem_inter.mpr ⟨h, (Finset.mem_filter.mp hl).1⟩)
  have disj : Disjoint (E \ D t) (T t ∩ L) :=
    Finset.disjoint_left.mpr fun _ he hl =>
      avoids (Finset.mem_sdiff.mp he).1 (Finset.mem_inter.mp hl).2
  have both : (E \ D t) ∪ (T t ∩ L) ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => extSub h) (fun h => intSub h)
  have lower := Finset.card_le_card both
  rw [Finset.card_union_of_disjoint disj] at lower
  have upper := Finset.card_union_le (D t) B
  rw [← tight ht] at upper
  have htD : (D t).card = k := (Finset.mem_filter.mp ht).2
  omega

-- from e02/library/l01
theorem internal_arc_capacity {V : Type} [Fintype V] [DecidableEq V]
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

-- from e02/library/l02
theorem six_root_good_child_of_second_le_four {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hdeg : (firstNeighbors r v).card = 6)
    (hmin : ∀ x, 6 ≤ (firstNeighbors r x).card)
    (hsec : (secondNeighbors r v).card ≤ 4) :
    ∃ t ∈ firstNeighbors r v, (firstNeighbors r t).card ≤ (secondNeighbors r t).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  let D := fun x => N x ∩ A
  let S := A ∪ B
  change A.card = 6 at hdeg
  change B.card ≤ 4 at hsec
  change ∀ x, 6 ≤ (N x).card at hmin
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hxu : r x u) (huz : r u z) (hn : z ∉ N x) :
      z ∈ secondNeighbors r x := by
    apply (template_mem_secondNeighbors r x z).2
    refine ⟨?_, fun e => hn ((nm x z).2 e), u, hxu, huz⟩
    rintro rfl
    exact hr.asymmetric hxu huz
  have cover {a : V} (ha : a ∈ A) : N a ⊆ D a ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
    · exact Finset.mem_union.mpr (.inr (path ((nm v a).1 ha) ((nm a z).1 hz) h))
  have upper {a : V} (ha : a ∈ A) : (N a).card ≤ (D a).card + B.card :=
    (Finset.card_le_card (cover ha)).trans (Finset.card_union_le _ _)
  have low {a : V} (ha : a ∈ A) : 2 ≤ (D a).card := by
    have := upper ha
    have := hmin a
    omega
  have small : ∃ t ∈ A, (D t).card ≤ 2 := by
    by_contra! h
    have l : (∑ _x ∈ A, (3 : ℕ)) ≤ ∑ x ∈ A, (D x).card :=
      Finset.sum_le_sum fun x hx => h x hx
    have c := internal_arc_capacity r hr A
    change 2 * (∑ x ∈ A, (D x).card) + A.card ≤ A.card * A.card at c
    rw [hdeg] at c
    simp [hdeg] at l
    omega
  obtain ⟨t, ht, h₂⟩ := small
  have hu := upper ht
  have hl := hmin t
  have dt : (D t).card = 2 := le_antisymm h₂ (low ht)
  have b4 : B.card = 4 := by omega
  have t6 : (N t).card = 6 := by omega
  have tight : N t = D t ∪ B := Finset.eq_of_subset_of_card_le (cover ht)
    ((Finset.card_union_le _ _).trans (by omega))
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb =>
    ((template_mem_secondNeighbors r v z).1 hb).2.1 ((nm v z).1 ha)
  have s10 : S.card = 10 := by
    change (A ∪ B).card = 10
    rw [Finset.card_union_of_disjoint dis, hdeg, b4]
  have into {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp (cover ha hz) with h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mp h).2)
    · exact Finset.mem_union.mpr (.inr h)
  obtain ⟨i, j, _, he⟩ := Finset.card_eq_two.mp dt
  have sink : ∃ u ∈ D t, ∀ z ∈ D t, ¬ r u z := by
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
  obtain ⟨u, hut, hsink⟩ := sink
  have uint : D u ⊆ secondNeighbors r t := by
    intro z hz
    obtain ⟨huz, hza⟩ := Finset.mem_inter.mp hz
    apply path ((nm t u).1 (Finset.mem_inter.mp hut).1) ((nm u z).1 huz)
    exact fun hn => hsink z (Finset.mem_inter.mpr ⟨hn, hza⟩) ((nm u z).1 huz)
  refine ⟨t, ht, ?_⟩
  change (N t).card ≤ (secondNeighbors r t).card
  by_contra hbad
  let C := secondNeighbors r t \ S
  have dc : Disjoint (D u) C := Finset.disjoint_left.mpr fun z hd hc =>
    (Finset.mem_sdiff.mp hc).2 (Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hd).2))
  have sc : D u ∪ C ⊆ secondNeighbors r t := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h => uint h) (fun h => (Finset.mem_sdiff.mp h).1)
  have c3 : C.card ≤ 3 := by
    have l := Finset.card_le_card sc
    rw [Finset.card_union_of_disjoint dc] at l
    have := low (Finset.mem_inter.mp hut).2
    omega
  have lb (b : V) (hb : b ∈ B) : 3 ≤ (N b ∩ S).card := by
    have htb : b ∈ N t := by rw [tight]; exact Finset.mem_union.mpr (.inr hb)
    have sub : N b ⊆ (N b ∩ S) ∪ C := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr
          ⟨path ((nm t b).1 htb) ((nm b z).1 hz) (fun hn => h (into ht hn)), h⟩))
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := hmin b
    omega
  have la : (∑ _x ∈ A, (6 : ℕ)) ≤ ∑ x ∈ A, (N x ∩ S).card := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.inter_eq_left.mpr (into hx)]
    exact hmin x
  have lbb : (∑ _x ∈ B, (3 : ℕ)) ≤ ∑ x ∈ B, (N x ∩ S).card :=
    Finset.sum_le_sum lb
  have cap := internal_arc_capacity r hr S
  change 2 * (∑ x ∈ A ∪ B, (N x ∩ S).card) + S.card ≤ S.card * S.card at cap
  rw [Finset.sum_union dis, s10] at cap
  simp [hdeg] at la
  simp [b4] at lbb
  omega

-- from e02/library/l03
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
    refine ⟨?_, fun e => hn ((nm x z).2 e), u, hxu, huz⟩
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
  have cap := internal_arc_capacity r hr B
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
    have hi := internal_arc_capacity r hr C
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

-- from e02/library/l04
def flowCovered {V : Type} [Fintype V] (y : V → ℕ) (p q : V → Prop) : Prop := by
  classical
  exact (∑ i, if p i then y i else 0) ≤ ∑ i, if q i then y i else 0

private theorem flowCovered_weaken {V : Type} [Fintype V] {y : V → ℕ}
    {p q p' q' : V → Prop} (h : flowCovered y p q)
    (hp : ∀ i, p' i → p i) (hq : ∀ i, q i → q' i) : flowCovered y p' q' := by
  classical
  have mono {s t : V → Prop} (hst : ∀ i, s i → t i) :
      (∑ i, if s i then y i else 0) ≤ ∑ i, if t i then y i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : s i
    · simp [hi, hst i hi]
    · simp [hi]
  exact ((mono hp).trans h).trans (mono hq)

private def flowProbe {V : Type} (r : V → V → Prop) (D : Finset V) :
    V ⊕ Unit → V ⊕ Unit → Prop
  | .inl i, .inl j => r i j
  | .inl i, .inr _ => i ∈ D
  | .inr _, _ => False

private theorem flowProbe_oriented {V : Type} {r : V → V → Prop}
    (hr : IsOriented r) (D : Finset V) : IsOriented (flowProbe r D) := by
  constructor
  · intro x
    cases x with
    | inl i => exact hr.loopless i
    | inr u => exact id
  · intro x z hxz
    cases x <;> cases z
    · exact hr.asymmetric hxz
    · exact id
    · exact False.elim hxz
    · exact False.elim hxz

theorem flowBall_exact_completion_test {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (B : Finset V) (y : V → ℕ) :
    ((∀ k, flowCovered y (fun i => r i k) (fun i => k ∈ secondNeighbors r i)) ∧
     (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
       (fun i => i ∉ D ∧ ∃ j ∈ D, r i j))) ↔
    (∀ (W : Type) [Fintype W] (s : V ⊕ W → V ⊕ W → Prop), IsOriented s →
      (∀ i j, s (.inl i) (.inl j) ↔ r i j) →
      (∀ i (t : W), s (.inl i) (.inr t) → i ∈ B) →
      ∀ z, flowCovered y (fun i => s (.inl i) z)
        (fun i => z ∈ secondNeighbors s (.inl i))) := by
  classical
  constructor
  · intro h W _ s _ hbase hboundary z
    cases z with
    | inl k =>
      apply flowCovered_weaken (h.1 k)
      · exact fun i hi => (hbase i k).1 hi
      · intro i hi
        obtain ⟨hne, hn, j, hij, hjk⟩ := (template_mem_secondNeighbors r i k).1 hi
        exact (template_mem_secondNeighbors s _ _).2
          ⟨fun e => hne (Sum.inl.inj e), fun e => hn ((hbase i k).1 e),
           .inl j, (hbase i j).2 hij, (hbase j k).2 hjk⟩
    | inr t =>
      let D := Finset.univ.filter (fun i => s (.inl i) (.inr t))
      have hd (i : V) : i ∈ D ↔ s (.inl i) (.inr t) := by simp [D]
      have hD : D ⊆ B := fun i hi => hboundary i t ((hd i).1 hi)
      apply flowCovered_weaken (h.2 D hD)
      · exact fun i hi => (hd i).2 hi
      · rintro i ⟨hi, j, hj, hij⟩
        exact (template_mem_secondNeighbors s _ _).2
          ⟨by simp, fun e => hi ((hd i).2 e), .inl j, (hbase i j).2 hij, (hd j).1 hj⟩
  · intro h
    have test (D : Finset V) (hD : D ⊆ B) (z : V ⊕ Unit) :
        flowCovered y (fun i => flowProbe r D (.inl i) z)
          (fun i => z ∈ secondNeighbors (flowProbe r D) (.inl i)) :=
      h Unit (flowProbe r D) (flowProbe_oriented hr D) (fun _ _ => Iff.rfl)
        (fun _ _ hi => hD hi) z
    constructor
    · intro k
      apply flowCovered_weaken (test ∅ (Finset.empty_subset B) (.inl k))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨hne, hn, w, hiw, hwk⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j =>
          exact (template_mem_secondNeighbors r i k).2
            ⟨fun e => hne (congrArg (Sum.inl : V → V ⊕ Unit) e), hn, j, hiw, hwk⟩
        | inr t => exact False.elim hwk
    · intro D hD
      apply flowCovered_weaken (test D hD (.inr ()))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨_, hn, w, hiw, hwt⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j => exact ⟨hn, j, hwt, hiw⟩
        | inr t => exact False.elim hwt

-- from e02/library/l05
noncomputable def flowPredSet {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ D, e i j)

private theorem flowPredSet_mem {I J : Type} [Fintype J] (e : I → J → Prop)
    (D : Finset I) (j : J) : j ∈ flowPredSet e D ↔ ∃ i ∈ D, e i j := by
  classical
  simp [flowPredSet]

private theorem flowPredSet_mono {I J : Type} [Fintype J] (e : I → J → Prop)
    {D T : Finset I} (h : D ⊆ T) : flowPredSet e D ⊆ flowPredSet e T := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := (flowPredSet_mem e D j).1 hj
  exact (flowPredSet_mem e T j).2 ⟨i, h hi, hij⟩

private def flowCopies {I : Type} (m : I → ℕ) (S : Finset I) :
    Finset (Σ i, Fin (m i)) :=
  S.sigma (fun _ => Finset.univ)

private theorem flowCopies_mem {I : Type} (m : I → ℕ) (S : Finset I)
    (x : Σ i, Fin (m i)) : x ∈ flowCopies m S ↔ x.1 ∈ S := by
  simp [flowCopies]

private theorem flowCopies_card {I : Type} (m : I → ℕ) (S : Finset I) :
    (flowCopies m S).card = ∑ i ∈ S, m i := by
  simp [flowCopies, Finset.card_sigma]

theorem flow_weighted_hall {I J : Type} [Fintype I] [Fintype J]
    (m : I → ℕ) (n : J → ℕ) (e : I → J → Prop) :
    (∀ D : Finset I, (∑ i ∈ D, m i) ≤ ∑ j ∈ flowPredSet e D, n j) ↔
    ∃ f : (Σ i, Fin (m i)) → (Σ j, Fin (n j)),
      Function.Injective f ∧ ∀ x, e x.1 (f x).1 := by
  classical
  let L := Σ i, Fin (m i)
  let R := Σ j, Fin (n j)
  let adj (x : L) : Finset R := Finset.univ.filter (fun z => e x.1 z.1)
  have hadj (x : L) (z : R) : z ∈ adj x ↔ e x.1 z.1 := by simp [adj]
  have hall : (∀ U : Finset L, U.card ≤ (U.biUnion adj).card) ↔
      ∃ f : L → R, Function.Injective f ∧ ∀ x, f x ∈ adj x :=
    Finset.all_card_le_biUnion_card_iff_existsInjective' adj
  have merge (U : Finset L) :
      U.biUnion adj = flowCopies n (flowPredSet e (U.image Sigma.fst)) := by
    ext z
    rw [flowCopies_mem, Finset.mem_biUnion, flowPredSet_mem]
    constructor
    · rintro ⟨x, hx, hxz⟩
      exact ⟨x.1, Finset.mem_image_of_mem _ hx, (hadj x z).1 hxz⟩
    · rintro ⟨i, hi, hiz⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨x, hx, (hadj x z).2 hiz⟩
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := hall.mp (by
      intro U
      rw [merge, flowCopies_card]
      have sub : U ⊆ flowCopies m (U.image Sigma.fst) := fun x hx =>
        (flowCopies_mem _ _ x).2 (Finset.mem_image_of_mem _ hx)
      have hc := Finset.card_le_card sub
      rw [flowCopies_card] at hc
      exact hc.trans (h _))
    exact ⟨f, hf, fun x => (hadj x _).1 (he x)⟩
  · rintro ⟨f, hf, he⟩ D
    have hc := hall.mpr ⟨f, hf, fun x => (hadj x _).2 (he x)⟩ (flowCopies m D)
    rw [merge, flowCopies_card, flowCopies_card] at hc
    have sub : (flowCopies m D).image Sigma.fst ⊆ D := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (flowCopies_mem _ _ x).1 hx
    exact hc.trans (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
      (by intros; exact Nat.zero_le _))

private theorem flowCovered_sets_iff {V : Type} [Fintype V] (y : V → ℕ)
    (p q : V → Prop) (S T : Finset V)
    (hp : ∀ i, i ∈ S ↔ p i) (hq : ∀ i, i ∈ T ↔ q i) :
    flowCovered y p q ↔ (∑ i ∈ S, y i) ≤ ∑ i ∈ T, y i := by
  classical
  have mass (s : V → Prop) (D : Finset V) (hs : ∀ i, i ∈ D ↔ s i) :
      (∑ i, if s i then y i else 0) = ∑ i ∈ D, y i := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hs i).symm
  unfold flowCovered
  rw [mass p S hp, mass q T hq]

theorem flow_exterior_cut_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (y : V → ℕ) (D : Finset V) :
    flowCovered y (fun i => i ∈ D) (fun i => i ∉ D ∧ ∃ j ∈ D, r i j) ↔
    2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ flowPredSet (fun b i => i = b ∨ r i b) D, y i := by
  classical
  let N := flowPredSet (fun b i => i = b ∨ r i b) D
  have memN (i : V) : i ∈ N ↔ ∃ j ∈ D, i = j ∨ r i j :=
    flowPredSet_mem _ D i
  have sub : D ⊆ N := fun i hi => (memN i).2 ⟨i, hi, Or.inl rfl⟩
  have diff (i : V) : i ∈ N \ D ↔ i ∉ D ∧ ∃ j ∈ D, r i j := by
    constructor
    · intro hi
      obtain ⟨hn, hd⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨j, hj, he⟩ := (memN i).1 hn
      rcases he with rfl | he
      · exact (hd hj).elim
      · exact ⟨hd, j, hj, he⟩
    · rintro ⟨hi, j, hj, hij⟩
      exact Finset.mem_sdiff.mpr ⟨(memN i).2 ⟨j, hj, Or.inr hij⟩, hi⟩
  calc
    _ ↔ ((∑ i ∈ D, y i) ≤ ∑ i ∈ N \ D, y i) :=
      flowCovered_sets_iff y _ _ D (N \ D) (fun _ => Iff.rfl) diff
    _ ↔ 2 * (∑ i ∈ D, y i) ≤ ∑ i ∈ N, y i := by
      have hc : (∑ i ∈ N \ D, y i) + (∑ i ∈ D, y i) = ∑ i ∈ N, y i :=
        Finset.sum_sdiff sub
      omega

open Classical in
theorem flow_exterior_matching {V : Type} [Fintype V]
    (r : V → V → Prop) (B : Finset V) (y : V → ℕ) :
    (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
      (fun i => i ∉ D ∧ ∃ j ∈ D, r i j)) ↔
    ∃ f : (Σ b : V, Fin (if b ∈ B then 2 * y b else 0)) → (Σ i : V, Fin (y i)),
      Function.Injective f ∧ ∀ x, (f x).1 = x.1 ∨ r (f x).1 x.1 := by
  classical
  let m (i : V) := if i ∈ B then 2 * y i else 0
  let e (b i : V) := i = b ∨ r i b
  rw [← flow_weighted_hall m y e]
  have mass (D : Finset V) :
      (∑ i ∈ D, m i) = 2 * ∑ i ∈ D.filter (fun i => i ∈ B), y i := by
    rw [Finset.mul_sum, Finset.sum_filter]
  constructor
  · intro h D
    let T := D.filter (fun i => i ∈ B)
    have ht : T ⊆ B := fun i hi => (Finset.mem_filter.mp hi).2
    have sub : T ⊆ D := fun i hi => (Finset.mem_filter.mp hi).1
    rw [mass]
    exact ((flow_exterior_cut_iff r y T).mp (h T ht)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (flowPredSet_mono e sub)
        (by intros; exact Nat.zero_le _))
  · intro h D hD
    apply (flow_exterior_cut_iff r y D).mpr
    have hd : D.filter (fun i => i ∈ B) = D := by
      ext i
      exact Finset.mem_filter.trans ⟨And.left, fun hi => ⟨hi, hD hi⟩⟩
    have hc := h D
    rwa [mass, hd] at hc

namespace BallFive

noncomputable def row (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (s i)

noncomputable def targets (s : ℕ → ℕ → Prop) (n i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun z => ¬ s i z ∧
    ∃ u ∈ Finset.range n, s i u ∧ s u z)

def model (m : ℕ) (s : ℕ → ℕ → Prop) : Prop :=
  IsOriented s ∧
  (∀ i < 5, 5 ≤ (row s (5+m) i).card) ∧
  (∀ i < 5, (targets s (5+m) i).card < (row s (5+m) i).card) ∧
  (∀ i < 5, ∀ j < m, s i (5+j) →
    (targets s (5+m) i).card + 5 < (row s (5+m) i).card + (row s (5+m) (5+j)).card)

theorem enumerate {V : Type} [DecidableEq V] (v : V) (A B : Finset V)
    (hA : A.card = 5) (hd : Disjoint A B) :
    ∃ f : ℕ → V,
      (∀ i < 5, f i ∈ A) ∧ (∀ j < B.card, f (5+j) ∈ B) ∧
      (Finset.range (5+B.card)).image f = A ∪ B ∧
      Set.InjOn f (↑(Finset.range (5+B.card)) : Set ℕ) := by
  classical
  let a : Fin 5 ≃ ↥A := (Finset.equivFinOfCardEq hA).symm
  let b : Fin B.card ≃ ↥B := (Finset.equivFinOfCardEq rfl).symm
  let f (i : ℕ) : V :=
    if hi : i < 5 then (a ⟨i, hi⟩).val
    else if hj : i-5 < B.card then (b ⟨i-5, hj⟩).val else v
  have fa (i : Fin 5) : f i.val = (a i).val := by simp [f, i.isLt]
  have fb (j : Fin B.card) : f (5+j.val) = (b j).val := by simp [f, j.isLt]
  have ha (i : ℕ) (hi : i < 5) : f i ∈ A := by
    rw [fa (⟨i, hi⟩ : Fin 5)]
    exact (a _).property
  have hb (j : ℕ) (hj : j < B.card) : f (5+j) ∈ B := by
    rw [fb (⟨j, hj⟩ : Fin B.card)]
    exact (b _).property
  have eqim : (Finset.range (5+B.card)).image f = A ∪ B := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hi' := Finset.mem_range.mp hi
      by_cases h : i < 5
      · exact Finset.mem_union.mpr (.inl (ha i h))
      · have hj : i-5 < B.card := by omega
        have he : 5+(i-5) = i := by omega
        exact Finset.mem_union.mpr (.inr (he ▸ hb (i-5) hj))
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · let i := a.symm (⟨z, h⟩ : ↥A)
        apply Finset.mem_image.mpr
        exact ⟨i.val, Finset.mem_range.mpr (by have := i.isLt; omega),
          (fa i).trans (by simp [i])⟩
      · let j := b.symm (⟨z, h⟩ : ↥B)
        apply Finset.mem_image.mpr
        exact ⟨5+j.val, Finset.mem_range.mpr (by have := j.isLt; omega),
          (fb j).trans (by simp [j])⟩
  refine ⟨f, ha, hb, eqim, ?_⟩
  apply Finset.card_image_iff.mp
  rw [eqim, Finset.card_union_of_disjoint hd, hA, Finset.card_range]

theorem bad_children_model {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (v : V) (hv : (firstNeighbors r v).card = 5)
    (hmin : ∀ x, 5 ≤ (firstNeighbors r x).card)
    (hbad : ∀ a ∈ firstNeighbors r v, (secondNeighbors r a).card < (firstNeighbors r a).card) :
    ∃ s, model (secondNeighbors r v).card s := by
  classical
  let N := firstNeighbors r
  let T := secondNeighbors r
  let A := N v
  let B := T v
  let S := A ∪ B
  let n := 5+B.card
  have nm (x z : V) : z ∈ N x ↔ r x z := by simp [N, firstNeighbors]
  have path {x u z : V} (hu : u ∈ N x) (hz : z ∈ N u) (hn : z ∉ N x) :
      z ∈ T x := by
    have e := (nm _ _).1 hu
    have g := (nm _ _).1 hz
    refine (template_mem_secondNeighbors r _ _).2 ⟨?_, fun h => hn ((nm _ _).2 h), u, e, g⟩
    rintro rfl
    exact hr.asymmetric e g
  have closed {a : V} (ha : a ∈ A) : N a ⊆ S := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union.mpr (.inl h)
    · exact Finset.mem_union.mpr (.inr (path ha hz h))
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb =>
    ((template_mem_secondNeighbors r v z).1 hb).2.1 ((nm _ _).1 ha)
  obtain ⟨f, fa, _, himage, hinj⟩ := enumerate v A B hv hd
  let s := fun i j => r (f i) (f j)
  have enumerated (z : V) : z ∈ S ↔ ∃ k ∈ Finset.range n, f k = z := by
    change z ∈ A ∪ B ↔ _
    rw [← himage, Finset.mem_image]
  have mass (U : Finset ℕ) (D : Finset V)
      (hm : ∀ k, k ∈ U ↔ k ∈ Finset.range n ∧ f k ∈ D) :
      U.card = (D ∩ S).card := by
    have sub : U ⊆ Finset.range n := fun i hi => ((hm i).1 hi).1
    have eqim : U.image f = D ∩ S := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hir, hid⟩ := (hm i).1 hi
        exact Finset.mem_inter.mpr ⟨hid, (enumerated _).2 ⟨i, hir, rfl⟩⟩
      · intro hz
        obtain ⟨hzd, hzs⟩ := Finset.mem_inter.mp hz
        obtain ⟨k, hkr, hkz⟩ := (enumerated z).1 hzs
        exact Finset.mem_image.mpr ⟨k, (hm k).2 ⟨hkr, hkz ▸ hzd⟩, hkz⟩
    rw [← eqim]
    exact (Finset.card_image_of_injOn
      (fun i hi j hj h => hinj (sub hi) (sub hj) h)).symm
  have rr (i : ℕ) : (row s n i).card = (N (f i) ∩ S).card := by
    apply mass
    intro k
    simp [row, s, nm]
  have ra (i : ℕ) (hi : i < 5) : (row s n i).card = (N (f i)).card := by
    rw [rr, Finset.inter_eq_left.mpr (closed (fa i hi))]
  have tt (i : ℕ) (hi : i < 5) : (targets s n i).card = (T (f i) ∩ S).card := by
    apply mass
    intro k
    constructor
    · intro hk
      obtain ⟨hkr, hn, u, _, h₁, h₂⟩ := Finset.mem_filter.mp hk
      exact ⟨hkr, path ((nm _ _).2 h₁) ((nm _ _).2 h₂) (fun h => hn ((nm _ _).1 h))⟩
    · rintro ⟨hkr, ht⟩
      obtain ⟨_, hn, u, h₁, h₂⟩ := (template_mem_secondNeighbors r _ _).1 ht
      obtain ⟨j, hj, hj'⟩ := (enumerated _).1 (closed (fa i hi) ((nm _ _).2 h₁))
      apply Finset.mem_filter.mpr
      exact ⟨hkr, hn, j, hj, by simpa only [s, hj'] using h₁,
        by simpa only [s, hj'] using h₂⟩
  refine ⟨s, ⟨fun i => hr.loopless (f i), fun {_ _} h => hr.asymmetric h⟩, ?_, ?_, ?_⟩
  · intro i hi
    change 5 ≤ (row s n i).card
    rw [ra i hi]
    exact hmin _
  · intro i hi
    change (targets s n i).card < (row s n i).card
    rw [tt i hi, ra i hi]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_lt (hbad _ (fa i hi))
  · intro i hi j _ he
    change (targets s n i).card + 5 < (row s n i).card + (row s n (5+j)).card
    rw [tt i hi, ra i hi, rr]
    let a := f i
    let b := f (5+j)
    let E := N b \ S
    have cover : N b ⊆ (N b ∩ S) ∪ E := by
      intro z hz
      by_cases h : z ∈ S
      · exact Finset.mem_union.mpr (.inl (Finset.mem_inter.mpr ⟨hz, h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩))
    have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have extSub : E ⊆ T a := by
      intro z hz
      obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hz
      exact path ((nm _ _).2 he) hbz (fun h => hout (closed (fa i hi) h))
    have dis : Disjoint (T a ∩ S) E := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
    have sum := Finset.card_le_card (Finset.union_subset
      (show T a ∩ S ⊆ T a from Finset.inter_subset_left) extSub)
    rw [Finset.card_union_of_disjoint dis] at sum
    have h₅ : 5 ≤ (N b).card := hmin _
    have hlt : (T a).card < (N a).card := hbad _ (fa i hi)
    change (T a ∩ S).card + 5 < (N a).card + (N b ∩ S).card
    omega

end BallFive



end Problem
