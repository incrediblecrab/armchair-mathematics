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

private noncomputable def ballSixArcs {V : Type} (r : V → V → Prop)
    (X Y : Finset V) : ℕ := by
  classical
  exact ∑ x ∈ X, ∑ y ∈ Y, if r x y then 1 else 0

private theorem ballSixRows {V : Type} [Fintype V] (r : V → V → Prop)
    (X Y : Finset V) [DecidableEq V] :
    (∑ x ∈ X, (firstNeighbors r x ∩ Y).card) = ballSixArcs r X Y := by
  classical
  unfold ballSixArcs
  apply Finset.sum_congr rfl
  intro x _
  have he : firstNeighbors r x ∩ Y = Y.filter (r x) := by
    ext y
    simp [firstNeighbors, and_comm]
  rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem ballSixPairBudget {V : Type} [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) (X Y : Finset V) :
    ballSixArcs r X Y + ballSixArcs r Y X + (X ∩ Y).card ≤ X.card * Y.card := by
  classical
  let f (x y : V) : ℕ := if r x y then 1 else 0
  have hp (x y : V) : f x y + f y x + (if x = y then 1 else 0) ≤ 1 := by
    by_cases e : x = y
    · subst y
      simp [f, hr.loopless]
    · by_cases h : r x y
      · simp [f, h, hr.asymmetric h, e]
      · by_cases k : r y x <;> simp [f, h, k, e]
  have hs := Finset.sum_le_sum (s := X) (fun x _ =>
    Finset.sum_le_sum (s := Y) (fun y _ => hp x y))
  have hd : (∑ x ∈ X, ∑ y ∈ Y, if x = y then 1 else 0 : ℕ) = (X ∩ Y).card := by
    have he : X ∩ Y = X.filter (fun x => x ∈ Y) := by ext; simp
    rw [he, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have flip : (∑ x ∈ X, ∑ y ∈ Y, f y x) = ∑ y ∈ Y, ∑ x ∈ X, f y x :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hs
  rw [flip, hd] at hs
  simpa [f, ballSixArcs, nsmul_eq_mul] using hs

theorem degreeSix_gapTwo_has_good {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (v : V)
    (hmin : ∀ z, 6 ≤ (firstNeighbors r z).card)
    (hv : (firstNeighbors r v).card = 6) (ht : (secondNeighbors r v).card = 4) :
    ∃ i ∈ firstNeighbors r v,
      (firstNeighbors r i).card ≤ (secondNeighbors r i).card := by
  classical
  let N := firstNeighbors r
  let A := N v
  let B := secondNeighbors r v
  have hA : A.card = 6 := hv
  have hB : B.card = 4 := ht
  have memN (i z : V) : z ∈ N i ↔ r i z := by simp [N, firstNeighbors]
  have outside {i j z : V} (hij : r i j) (hjz : r j z) (hout : z ∉ N i) :
      z ∈ secondNeighbors r i := by
    apply (template_mem_secondNeighbors r i z).2
    refine ⟨?_, fun h => hout ((memN i z).2 h), j, hij, hjz⟩
    rintro rfl
    exact hr.asymmetric hij hjz
  have split {i : V} (hi : i ∈ A) : N i ⊆ A ∪ B := by
    intro z hz
    by_cases h : z ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (outside ((memN v i).1 hi) ((memN i z).1 hz) h)
  have size {i : V} (hi : i ∈ A) :
      (N i).card ≤ (N i ∩ A).card + (N i ∩ B).card := by
    have sub : N i ⊆ (N i ∩ A) ∪ (N i ∩ B) := by
      intro z hz
      rcases Finset.mem_union.mp (split hi hz) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, h⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have eint (X Y : Finset V) :
      (∑ x ∈ X, (N x ∩ Y).card) = ballSixArcs r X Y := ballSixRows r X Y
  have aa := ballSixPairBudget hr A A
  have ab := ballSixPairBudget hr A B
  have bb := ballSixPairBudget hr B B
  simp only [Finset.inter_self, hA, hB] at aa ab bb
  have sums := Finset.sum_le_sum (s := A) (fun i hi => (hmin i).trans (size hi))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, eint, hA] at sums
  have inside {i : V} (hi : i ∈ A) : 2 ≤ (N i ∩ A).card := by
    have hbnd := Finset.card_le_card (Finset.inter_subset_right (s₁ := N i) (s₂ := B))
    have h := size hi
    have hm : 6 ≤ (N i).card := hmin i
    omega
  have small : ∃ i ∈ A, (N i ∩ A).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := A) (fun i hi => show 3 ≤ (N i ∩ A).card from hn i hi)
    simp only [Finset.sum_const, nsmul_eq_mul, hA, eint] at hh
    omega
  have sparse : ∃ b ∈ B, (N b ∩ A).card + (N b ∩ B).card ≤ 2 := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := B) (fun b hb =>
      show 3 ≤ (N b ∩ A).card + (N b ∩ B).card from hn b hb)
    simp only [Finset.sum_const, nsmul_eq_mul, hB, Finset.sum_add_distrib, eint] at hh
    omega
  obtain ⟨i, hi, hsmall⟩ := small
  obtain ⟨b, hb, hsparse⟩ := sparse
  have hI : (N i ∩ A).card = 2 := le_antisymm hsmall (inside hi)
  have subB : N i ∩ B ⊆ B := Finset.inter_subset_right
  have hbnd := Finset.card_le_card subB
  have hsize := size hi
  have hm : 6 ≤ (N i).card := hmin i
  have six : (N i).card = 6 := by omega
  have eqB := Finset.eq_of_subset_of_card_le subB (show B.card ≤ (N i ∩ B).card by omega)
  have hib : r i b := (memN i b).1 (Finset.mem_inter.mp (eqB.symm ▸ hb)).1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (N i ∩ A).card by omega)
  have heq : ({x,y} : Finset V) = N i ∩ A := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp [hI, hxy]
  have child : ∃ j ∈ N i ∩ A, ∀ z ∈ N i ∩ A, ¬ r j z := by
    by_cases h : r x y
    · refine ⟨y, hy, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.asymmetric h
      · exact hr.loopless _
    · refine ⟨x, hx, ?_⟩
      intro z hz
      rw [← heq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hr.loopless _
      · exact h
  obtain ⟨j, hj, hjmiss⟩ := child
  let X := N j ∩ A
  let Y := N b \ (A ∪ B)
  have capX : 2 ≤ X.card := inside (Finset.mem_inter.mp hj).2
  have capY : 4 ≤ Y.card := by
    have sub : N b ⊆ ((N b ∩ A) ∪ (N b ∩ B)) ∪ Y := by
      intro z hz
      by_cases h : z ∈ A ∪ B
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp h with ha | hb'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hb'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
    have h₁ := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h₂ := Finset.card_union_le (N b ∩ A) (N b ∩ B)
    have h₃ : 6 ≤ (N b).card := hmin b
    omega
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2 (Finset.mem_union_left _ (Finset.mem_inter.mp hz).2))
  have sub : X ∪ Y ⊆ secondNeighbors r i := by
    intro z hz
    rcases Finset.mem_union.mp hz with hx' | hy'
    · obtain ⟨hjz, hza⟩ := Finset.mem_inter.mp hx'
      refine outside ((memN i j).1 (Finset.mem_inter.mp hj).1) ((memN j z).1 hjz) ?_
      exact fun hz' => hjmiss z (Finset.mem_inter.mpr ⟨hz', hza⟩) ((memN j z).1 hjz)
    · obtain ⟨hbz, hout⟩ := Finset.mem_sdiff.mp hy'
      exact outside hib ((memN b z).1 hbz) (fun hz' => hout (split hi hz'))
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at total
  have good : (N i).card ≤ (secondNeighbors r i).card := by omega
  exact ⟨i, hi, good⟩



end Problem
