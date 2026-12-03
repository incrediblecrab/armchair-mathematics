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

private theorem low_internal_indegree {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (U : Finset V) (hu : U.Nonempty) :
    ∃ z ∈ U, 2 * (firstNeighbors (fun a b => r b a) z ∩ U).card < U.card := by
  classical
  let I (z : V) := firstNeighbors (fun a b => r b a) z ∩ U
  let O (z : V) := firstNeighbors r z ∩ U
  have count (s : V → V → Prop) (z : V) :
      (firstNeighbors s z ∩ U).card = ∑ a ∈ U, if s z a then 1 else 0 := by
    have he : firstNeighbors s z ∩ U = U.filter (s z) := by
      ext a
      simp [firstNeighbors, and_comm]
    rw [he, ← Finset.sum_filter]
    simp
  have hsum : (∑ z ∈ U, (I z).card) = ∑ z ∈ U, (O z).card := by
    dsimp only [I, O]
    simp_rw [count]
    rw [Finset.sum_comm]
  have someLow : ∃ z ∈ U, (I z).card ≤ (O z).card := by
    by_contra! hn
    obtain ⟨z, hz⟩ := hu
    have hlt : (∑ a ∈ U, (O a).card) < ∑ a ∈ U, (I a).card :=
      Finset.sum_lt_sum (fun a ha => (hn a ha).le) ⟨z, hz, hn z hz⟩
    omega
  obtain ⟨z, hz, hlow⟩ := someLow
  have im (a : V) : a ∈ I z ↔ r a z ∧ a ∈ U := by simp [I, firstNeighbors]
  have om (a : V) : a ∈ O z ↔ r z a ∧ a ∈ U := by simp [O, firstNeighbors]
  have hd : Disjoint (I z) (O z) := Finset.disjoint_left.mpr
    (fun a hi ho => hr.asymmetric ((im a).mp hi).1 ((om a).mp ho).1)
  have hn : z ∉ I z ∪ O z := by
    rw [Finset.mem_union, im, om]
    simp [hr.loopless]
  have sub : insert z (I z ∪ O z) ⊆ U := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hz
    rcases Finset.mem_union.mp h with hi | ho
    · exact ((im a).mp hi).2
    · exact ((om a).mp ho).2
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd] at hc
  exact ⟨z, hz, by change 2 * (I z).card < U.card; omega⟩

theorem multi_dominating_cut {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (D : Finset V) (b : ℕ)
    (dom : ∀ x, b ≤ (firstNeighbors (fun i j => r j i) x ∩ D).card)
    (v : V) (k : ℕ)
    (cut : (secondNeighbors r v ∩ D).card + k ≤ (firstNeighbors r v ∩ D).card) :
    k + 2 * b ≤ D.card ∧ (D.card = k + 2 * b →
      D \ (firstNeighbors r v ∩ D) = secondNeighbors r v ∩ D ∧
      (secondNeighbors r v ∩ D).card = b ∧
      firstNeighbors (fun i j => r j i) v ∩ D = secondNeighbors r v ∩ D) := by
  let S := firstNeighbors r v ∩ D
  let T := secondNeighbors r v ∩ D
  let Z := D \ S
  let U := Z \ T
  let pred := firstNeighbors (fun i j => r j i)
  have nf (a c : V) : c ∈ firstNeighbors r a ↔ r a c := by
    classical simp [firstNeighbors]
  have pm (a c : V) : c ∈ pred a ↔ r c a := by
    classical simp [pred, firstNeighbors]
  have sm (c : V) : c ∈ S ↔ r v c ∧ c ∈ D := by
    simp only [S, Finset.mem_inter, nf]
  change T.card + k ≤ S.card at cut
  have sD : S ⊆ D := fun c hc => ((sm c).mp hc).2
  have split : Z.card + S.card = D.card := Finset.card_sdiff_add_card_eq_card sD
  have tZ : T ⊆ Z := by
    intro c hc
    obtain ⟨ht, hd⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_sdiff.mpr ⟨hd, fun h =>
      ((template_mem_secondNeighbors r v c).mp ht).2.1 ((sm c).mp h).1⟩
  have splitU : U.card + T.card = Z.card := Finset.card_sdiff_add_card_eq_card tZ
  have predZ : pred v ∩ D ⊆ Z := by
    intro c hc
    obtain ⟨hi, hd⟩ := Finset.mem_inter.mp hc
    exact Finset.mem_sdiff.mpr ⟨hd, fun hs =>
      hr.asymmetric ((pm v c).mp hi) ((sm c).mp hs).1⟩
  have dv (x : V) : b ≤ (pred x ∩ D).card := dom x
  have zlb := (dv v).trans (Finset.card_le_card predZ)
  have strict_of_nonempty (hu : U.Nonempty) : k + 2 * b < D.card := by
    obtain ⟨z, hz, hlow⟩ := low_internal_indegree r hr U hu
    change 2 * (pred z ∩ U).card < U.card at hlow
    obtain ⟨hzZ, hzT⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzD, hzS⟩ := Finset.mem_sdiff.mp hzZ
    have sub : pred z ∩ D ⊆ (pred z ∩ U) ∪ T := by
      intro a ha
      obtain ⟨haz, haD⟩ := Finset.mem_inter.mp ha
      by_cases ht : a ∈ T
      · exact Finset.mem_union.mpr (Or.inr ht)
      apply Finset.mem_union.mpr
      left
      refine Finset.mem_inter.mpr ⟨haz, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨haD, ?_⟩, ht⟩⟩
      intro haS
      have hva := ((sm a).mp haS).1
      have hrz := (pm z a).mp haz
      apply hzT
      apply Finset.mem_inter.mpr
      refine ⟨(template_mem_secondNeighbors r v z).mpr
        ⟨?_, fun hvz => hzS ((sm z).mpr ⟨hvz, hzD⟩), a, hva, hrz⟩, hzD⟩
      rintro rfl
      exact hr.asymmetric hva hrz
    have hle := (dv z).trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    omega
  by_cases hu : U.Nonempty
  · have hs := strict_of_nonempty hu
    exact ⟨hs.le, fun he => (hs.ne he.symm).elim⟩
  have heU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
  have zero : U.card = 0 := by simp [heU]
  have hZT : Z = T := (Finset.eq_of_subset_of_card_le tZ (by omega)).symm
  refine ⟨by omega, ?_⟩
  intro he
  change Z = T ∧ T.card = b ∧ pred v ∩ D = T
  refine ⟨hZT, by omega, ?_⟩
  rw [← hZT]
  exact Finset.eq_of_subset_of_card_le predZ (by have := dv v; omega)

noncomputable def gapAtMostTwo {V : Type} [Fintype V] (r : V → V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    (firstNeighbors r v).card ≤ (secondNeighbors r v).card + 2

theorem lowGap_double_cover {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ p, r p x ∧
      (firstNeighbors r p).card = (secondNeighbors r p).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ z, z ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card)
    (x : V) :
    2 ≤ (firstNeighbors (fun i j => r j i) x ∩ gapAtMostTwo r).card := by
  obtain ⟨p, hpx, hgap⟩ := cover x
  let D : Finset V := {p,x}
  have hne : p ≠ x := by
    rintro rfl
    exact hr.loopless _ hpx
  have two : D.card = 2 := by simp [D, hne]
  have nf (a b : V) : b ∈ firstNeighbors r a ↔ r a b := by
    classical simp [firstNeighbors]
  have hbx := bad x
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (firstNeighbors r x).card by omega)
  have hxq := (nf x q).mp hq
  have hqd : q ∉ D := by
    simp only [D, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact hr.asymmetric hpx hxq
    · exact hr.loopless _ hxq
  obtain ⟨y, hyd, hy⟩ := budget D ⟨p, by simp [D]⟩ ⟨q, hqd⟩
  let S := firstNeighbors r y ∩ D
  let T := secondNeighbors r y ∩ D
  change (firstNeighbors r y).card + T.card ≤ (secondNeighbors r y).card + S.card at hy
  have hby := bad y
  have sub : S ⊆ D := fun z hz => (Finset.mem_inter.mp hz).2
  have cap := Finset.card_le_card sub
  have low : (firstNeighbors r y).card ≤ (secondNeighbors r y).card + 2 := by omega
  have hyx : r y x := by
    by_contra hn
    have single : S ⊆ {p} := by
      intro z hz
      obtain ⟨ha, hd⟩ := Finset.mem_inter.mp hz
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · simp
      · exact (hn ((nf _ _).mp ha)).elim
    have eq : S = {p} := Finset.eq_of_subset_of_card_le single (by
      rw [Finset.card_singleton]; omega)
    have hpa : p ∈ S := by rw [eq]; simp
    have hyp := (nf y p).mp (Finset.mem_inter.mp hpa).1
    have hxt : x ∈ secondNeighbors r y := by
      apply (template_mem_secondNeighbors _ _ _).mpr
      refine ⟨?_, hn, p, hyp, hpx⟩
      rintro rfl
      exact hyd (by simp [D])
    have ht : x ∈ T := Finset.mem_inter.mpr ⟨hxt, by simp [D]⟩
    have hpos := Finset.card_pos.mpr ⟨x, ht⟩
    have hsc : S.card = 1 := by rw [eq, Finset.card_singleton]
    omega
  have hyp : y ≠ p := fun e => hyd (by simp [e, D])
  let J := firstNeighbors (fun i j => r j i) x ∩ gapAtMostTwo r
  have jm (a : V) : a ∈ J ↔ r a x ∧
      (firstNeighbors r a).card ≤ (secondNeighbors r a).card + 2 := by
    classical simp [J, gapAtMostTwo, firstNeighbors]
  have jsub : ({y,p} : Finset V) ⊆ J := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (jm _).mpr ⟨hyx, low⟩
    · exact (jm _).mpr ⟨hpx, by omega⟩
  have hc := Finset.card_le_card jsub
  have pairCard : ({y,p} : Finset V).card = 2 := by simp [hyp]
  rw [pairCard] at hc
  exact hc

theorem second_layer_bound_of_cut {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r)
    (bad : ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card)
    (cover : ∀ x, ∃ p, r p x ∧
      (firstNeighbors r p).card = (secondNeighbors r p).card + 1)
    (budget : ∀ D : Finset V, D.Nonempty → (∃ z, z ∉ D) →
      ∃ v ∉ D, (firstNeighbors r v).card + (secondNeighbors r v ∩ D).card ≤
        (secondNeighbors r v).card + (firstNeighbors r v ∩ D).card) :
    7 ≤ (gapAtMostTwo r).card ∧ ((gapAtMostTwo r).card = 7 →
      ∃ v ∉ gapAtMostTwo r,
        (firstNeighbors r v).card = (secondNeighbors r v).card + 3 ∧
        (firstNeighbors r v ∩ gapAtMostTwo r).card = 5 ∧
        (secondNeighbors r v ∩ gapAtMostTwo r).card = 2 ∧
        firstNeighbors (fun i j => r j i) v ∩ gapAtMostTwo r =
          secondNeighbors r v ∩ gapAtMostTwo r) := by
  let K := gapAtMostTwo r
  change 7 ≤ K.card ∧ (K.card = 7 → _)
  by_cases big : 7 < K.card
  · exact ⟨big.le, fun he => (big.ne he.symm).elim⟩
  have memK (v : V) : v ∈ K ↔ (firstNeighbors r v).card ≤ (secondNeighbors r v).card + 2 := by
    classical simp [K, gapAtMostTwo]
  obtain ⟨p, _, hp⟩ := cover (Classical.arbitrary V)
  have hK : K.Nonempty := ⟨p, (memK p).mpr (by omega)⟩
  have keep : ∃ z, z ∉ K := by
    by_contra! hall
    have eq : K = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      exact hall a
    have hor : IsOriented (fun i j => r j i) :=
      ⟨fun a => hr.loopless a, fun {_ _} h => hr.asymmetric h⟩
    obtain ⟨z, _, hz⟩ := low_internal_indegree (fun i j => r j i) hor
      Finset.univ Finset.univ_nonempty
    change 2 * (firstNeighbors r z ∩ Finset.univ).card < (Finset.univ : Finset V).card at hz
    rw [Finset.inter_univ, ← eq] at hz
    obtain ⟨a, ha⟩ := exists_good_of_outdegree_le_four r hr ⟨z, by omega⟩
    exact (bad a).not_ge ha
  obtain ⟨v, hv, hcut⟩ := budget K hK keep
  have hnot := mt (memK v).mpr hv
  let k := (firstNeighbors r v).card - (secondNeighbors r v).card
  have hdeg : (firstNeighbors r v).card = (secondNeighbors r v).card + k := by
    dsimp [k]; omega
  have hk : 3 ≤ k := by omega
  obtain ⟨bound, sharp⟩ := multi_dominating_cut r hr K 2
    (lowGap_double_cover r hr bad cover budget) v k (by omega)
  refine ⟨by omega, fun hseven => ?_⟩
  obtain ⟨hz, ht, hi⟩ := sharp (by omega)
  have sub : firstNeighbors r v ∩ K ⊆ K := fun a ha => (Finset.mem_inter.mp ha).2
  have split := Finset.card_sdiff_add_card_eq_card sub
  rw [hz] at split
  have five : (firstNeighbors r v ∩ K).card = 5 := by omega
  have three : k = 3 := by omega
  rw [three] at hdeg
  exact ⟨v, hv, hdeg, five, ht, hi⟩

end VertexDeletion



end Problem
