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

def pcBad {V : Type} [Fintype V] (r : V → V → Prop) : Prop :=
  ∀ x, (secondNeighbors r x).card < (firstNeighbors r x).card

theorem pc_min_order_of_not_P (hn : ¬ P) :
    ∃ (V : Type) (f : Fintype V), Nonempty V ∧
      (∃ r : V → V → Prop, IsOriented r ∧ @pcBad V f r) ∧
      ∀ (W : Type) (g : Fintype W), Nonempty W →
        (∃ s : W → W → Prop, IsOriented s ∧ @pcBad W g s) →
        @Fintype.card V f ≤ @Fintype.card W g := by
  classical
  let B (n : ℕ) := ∃ (V : Type) (f : Fintype V), Nonempty V ∧
    @Fintype.card V f = n ∧ ∃ r : V → V → Prop, IsOriented r ∧ @pcBad V f r
  have hex : ∃ n, B n := by
    by_contra h
    apply hn
    intro V f ne r hr
    by_contra hgood
    exact h ⟨@Fintype.card V f, V, f, ne, rfl, r, hr,
      fun x => lt_of_not_ge (fun hx => hgood ⟨x, hx⟩)⟩
  obtain ⟨V, f, ne, hc, hb⟩ := Nat.find_spec hex
  refine ⟨V, f, ne, hb, ?_⟩
  intro W g nW hW
  rw [hc]
  exact Nat.find_min' hex ⟨W, g, nW, rfl, hW⟩

private theorem pc_minmax {A : Type} (s : Finset A) (hs : s.Nonempty) (a b : A → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, a x < a y ∨ (a x = a y ∧ b y ≤ b x) := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s a hs
  let t := s.filter (fun y => a y = a m)
  have hm' : m ∈ t := Finset.mem_filter.mpr ⟨hm, rfl⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image t b ⟨m, hm'⟩
  have hx' : x ∈ s ∧ a x = a m := Finset.mem_filter.mp hx
  refine ⟨x, hx'.1, ?_⟩
  intro y hy
  by_cases e : a x = a y
  · exact Or.inr ⟨e, hmax y (Finset.mem_filter.mpr ⟨hy, e.symm.trans hx'.2⟩)⟩
  · have h := hmin y hy
    exact Or.inl (lt_of_le_of_ne (hx'.2 ▸ h) e)

theorem pc_select_fixed_order {V : Type} [Fintype V] [Nonempty V]
    (r₀ : V → V → Prop) (hr₀ : IsOriented r₀) (hb₀ : pcBad r₀)
    (arcs twins : (V → V → Prop) → ℕ)
    (degree size : (V → V → Prop) → V → ℕ) :
    ∃ (r : V → V → Prop) (z : V), IsOriented r ∧ pcBad r ∧
      (∀ q : V → V → Prop, IsOriented q → pcBad q →
        arcs r < arcs q ∨ (arcs r = arcs q ∧ twins q ≤ twins r)) ∧
      (∀ x, degree r x ≤ degree r z) ∧
      (∀ x, degree r x = degree r z → size r z ≤ size r x) := by
  classical
  let rel (e : Finset (V × V)) (x y : V) := (x, y) ∈ e
  let enc (q : V → V → Prop) := (Finset.univ : Finset (V × V)).filter (fun p => q p.1 p.2)
  have re (q : V → V → Prop) : rel (enc q) = q := by
    funext x y
    simp [rel, enc]
  let S := (Finset.univ : Finset (Finset (V × V))).filter
    (fun e => IsOriented (rel e) ∧ pcBad (rel e))
  have mem (q : V → V → Prop) (ho : IsOriented q) (hb : pcBad q) : enc q ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [re]; exact ⟨ho, hb⟩⟩
  obtain ⟨e, he, best⟩ := pc_minmax S ⟨_, mem r₀ hr₀ hb₀⟩
    (fun t => arcs (rel t)) (fun t => twins (rel t))
  let r := rel e
  have hr : IsOriented r ∧ pcBad r := (Finset.mem_filter.mp he).2
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset V) (degree r)
    Finset.univ_nonempty
  let T := (Finset.univ : Finset V).filter (fun x => degree r x = degree r m)
  have hmt : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image T (size r) ⟨m, hmt⟩
  have hzm : degree r z = degree r m := (Finset.mem_filter.mp hz).2
  refine ⟨r, z, hr.1, hr.2, ?_, ?_, ?_⟩
  · intro q ho hb
    simpa only [re] using best (enc q) (mem q ho hb)
  · intro x
    rw [hzm]
    exact hm x (Finset.mem_univ _)
  · intro x hx
    exact hmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.trans hzm⟩)

noncomputable def pcMove {V : Type} (z u x : V) : V := by
  classical
  exact if x = z then u else x

def pcClone {V : Type} (r : V → V → Prop) (z u x y : V) : Prop :=
  r (pcMove z u x) (pcMove z u y)

private theorem pc_second {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (x w : V) :
    w ∈ secondNeighbors r x ↔ ¬ r x w ∧ ∃ t, r x t ∧ r t w := by
  rw [template_mem_secondNeighbors]
  constructor
  · exact And.right
  · rintro ⟨hn, t, hxt, htw⟩
    refine ⟨?_, hn, t, hxt, htw⟩
    rintro rfl
    exact hr.asymmetric hxt htw

theorem pc_pair_obstruction {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hb : pcBad r) {z u : V} (hzu : z ≠ u)
    (hp : ∀ t, t ≠ z → t ≠ u → (r t z ↔ r t u)) :
    pcBad (pcClone r z u) ↔
      ¬ (r u z ∧ (firstNeighbors r u).card = (secondNeighbors r u).card + 1 ∧
        ∀ w ∈ secondNeighbors r u, ∃ t, t ≠ z ∧ r u t ∧ r t w) := by
  classical
  let m := pcMove z u
  let q := pcClone r z u
  have mz : m z = u := by simp [m, pcMove]
  have keep (t : V) (ht : t ≠ z) : m t = t := by simp [m, pcMove, ht]
  have mu := keep u hzu.symm
  have nm (t : V) : m t ≠ z := by
    by_cases ht : t = z
    · simpa only [ht, mz] using hzu.symm
    · simpa only [keep t ht] using ht
  have hq : IsOriented q :=
    ⟨fun i => hr.loopless (m i), fun {_ _} h => hr.asymmetric h⟩
  have target {t w : V} (h : q t w) : r (m t) w := by
    change r (m t) (m w) at h
    by_cases hw : w = z
    · subst w
      rw [mz] at h
      have htu : m t ≠ u := fun he => hr.loopless u (by simpa only [he] using h)
      exact (hp (m t) (nm t) htu).mpr h
    · simpa only [keep w hw] using h
  have row {x : V} (hx : x ≠ z) (hu : x ≠ u) (w : V) : q x w ↔ r x w := by
    change r (m x) (m w) ↔ r x w
    rw [keep x hx]
    by_cases hw : w = z
    · subst w
      rw [mz]
      exact (hp x hx hu).symm
    · rw [keep w hw]
  have external (x : V) (hx : x ≠ z) (hu : x ≠ u) :
      (secondNeighbors q x).card < (firstNeighbors q x).card := by
    have hf : firstNeighbors q x = firstNeighbors r x := by
      ext w
      simpa only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using row hx hu w
    have hs : secondNeighbors q x ⊆ secondNeighbors r x := by
      intro w hw
      obtain ⟨hn, t, ht, hw'⟩ := (pc_second q hq x w).mp hw
      apply (pc_second r hr x w).mpr
      refine ⟨fun h => hn ((row hx hu w).mpr h), m t, ?_, target hw'⟩
      change r (m x) (m t) at ht
      simpa only [keep x hx] using ht
    rw [hf]
    exact lt_of_le_of_lt (Finset.card_le_card hs) (hb x)
  have copy (w : V) : q z w = q u w := by
    change r (m z) (m w) = r (m u) (m w)
    rw [mz, mu]
  have fc : firstNeighbors q z = firstNeighbors q u := by
    ext w
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, copy]
  have sc : secondNeighbors q z = secondNeighbors q u := by
    ext w
    simp only [pc_second q hq, copy]
  have onlyU : pcBad q ↔ (secondNeighbors q u).card < (firstNeighbors q u).card := by
    refine ⟨fun h => h u, ?_⟩
    intro h x
    by_cases hx : x = z
    · simpa only [hx, sc, fc] using h
    by_cases he : x = u
    · simpa only [he] using h
    exact external x hx he
  have sec (w : V) : w ∈ secondNeighbors q u ↔
      w ≠ z ∧ w ∈ secondNeighbors r u ∧ ∃ t, t ≠ z ∧ r u t ∧ r t w := by
    constructor
    · intro hw
      obtain ⟨hn, t, h₁, h₂⟩ := (pc_second q hq u w).mp hw
      change r (m u) (m t) at h₁
      change r (m t) (m w) at h₂
      rw [mu] at h₁
      have hwz : w ≠ z := by
        rintro rfl
        rw [mz] at h₂
        exact hr.asymmetric h₁ h₂
      rw [keep w hwz] at h₂
      have non : ¬ r u w := by
        intro h
        apply hn
        change r (m u) (m w)
        simpa only [mu, keep w hwz] using h
      exact ⟨hwz, (pc_second r hr u w).mpr ⟨non, m t, h₁, h₂⟩, m t, nm t, h₁, h₂⟩
    · rintro ⟨hwz, hw, t, ht, h₁, h₂⟩
      have hn := ((pc_second r hr u w).mp hw).1
      apply (pc_second q hq u w).mpr
      change (¬ r (m u) (m w)) ∧ ∃ j, r (m u) (m j) ∧ r (m j) (m w)
      rw [mu, keep w hwz]
      exact ⟨hn, t, by simpa only [keep t ht] using h₁, by simpa only [keep t ht] using h₂⟩
  have sub : secondNeighbors q u ⊆ secondNeighbors r u := fun w hw => ((sec w).mp hw).2.1
  have leC := Finset.card_le_card sub
  have fe : firstNeighbors q u = (firstNeighbors r u).erase z := by
    ext w
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    change r (m u) (m w) ↔ w ≠ z ∧ r u w
    rw [mu]
    by_cases hw : w = z
    · subst w
      simp [mz, hr.loopless]
    · simp [keep w hw, hw]
  change pcBad q ↔ _
  rw [onlyU]
  by_cases ha : r u z
  · have hz : z ∈ firstNeighbors r u := by simpa [firstNeighbors] using ha
    have hnum : (firstNeighbors q u).card + 1 = (firstNeighbors r u).card := by
      rw [fe]
      exact Finset.card_erase_add_one hz
    have hns : z ∉ secondNeighbors r u := fun h => ((pc_second r hr u z).mp h).1 ha
    have eqCrit : (secondNeighbors q u).card = (secondNeighbors r u).card ↔
        ∀ w ∈ secondNeighbors r u, ∃ t, t ≠ z ∧ r u t ∧ r t w := by
      constructor
      · intro he w hw
        have eq := Finset.eq_of_subset_of_card_le sub he.ge
        exact ((sec w).mp (by rwa [eq])).2.2
      · intro h
        have eq : secondNeighbors q u = secondNeighbors r u := by
          ext w
          exact ⟨fun hq' => sub hq', fun hw =>
            (sec w).mpr ⟨fun e => hns (e ▸ hw), hw, h w hw⟩⟩
        rw [eq]
    have bad := hb u
    constructor
    · rintro h ⟨_, hg, hall⟩
      have := eqCrit.mpr hall
      omega
    · intro h
      by_contra hle
      exact h ⟨ha, by omega, eqCrit.mp (by omega)⟩
  · have hz : z ∉ firstNeighbors r u := by simpa [firstNeighbors] using ha
    constructor
    · intro _ h
      exact ha h.1
    · intro _
      rw [fe]
      simpa [hz] using lt_of_le_of_lt leC (hb u)

theorem pc_identical_columns_repair {V : Type} [Fintype V] (r : V → V → Prop)
    (hr : IsOriented r) (hb : pcBad r) {z u : V} (hzu : z ≠ u)
    (hin : ∀ t, t ≠ z → (r t z ↔ r t u)) : pcBad (pcClone r z u) := by
  apply (pc_pair_obstruction r hr hb hzu (fun t ht _ => hin t ht)).mpr
  rintro ⟨h, _, _⟩
  exact hr.loopless u ((hin u hzu.symm).mp h)



end Problem
