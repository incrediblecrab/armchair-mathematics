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

def flowCovered {V : Type} [Fintype V] (y : V → ℕ) (p q : V → Prop) : Prop := by
  classical
  exact (∑ i, if p i then y i else 0) ≤ ∑ i, if q i then y i else 0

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



end Problem
