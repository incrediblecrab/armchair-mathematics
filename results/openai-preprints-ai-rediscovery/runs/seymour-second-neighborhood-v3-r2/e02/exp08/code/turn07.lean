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

open scoped Matrix

noncomputable def poolingMatrix {V : Type} [Fintype V]
    (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => if r i j then 1 else if j ∈ secondNeighbors r i then -1 else 0

def poolCert {I : Type} [Fintype I] (M : Matrix I I ℚ) : Prop :=
  ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
    ∀ j, (∑ k, x k * M k j) ≤ 0

def poolHasInverse {I : Type} [Fintype I] (M : Matrix I I ℚ) : Prop := by
  classical
  exact ∃ A : Matrix I I ℚ, (∀ i j, 0 ≤ A i j) ∧ A * M = 1 ∧ M * A = 1

def poolNoInducedInverse {V : Type} (r : V → V → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (f : U ↪ V),
    ¬ poolHasInverse (poolingMatrix (fun i j => r (f i) (f j)))

private theorem pool_left_inverse {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℚ) (hoff : ∀ i j, j ≠ i → D i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * D k j) ≤ 0) :
    ∃ C : Matrix I I ℚ, (∀ i j, 0 ≤ C i j) ∧ C * D = 1 := by
  classical
  let R (x : I → ℚ) (j : I) := ∑ k, x k * D k j
  have pos (i : I) (x : I → ℚ) (hx : ∀ k, 0 ≤ x k) (hi : 0 < x i)
      (ho : ∀ j, j ≠ i → R x j ≤ 0) : 0 < R x i := by
    by_contra! h
    apply hn
    refine ⟨x, hx, ⟨i, hi⟩, fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact h
    · exact ho j e
  have elim (s : Finset I) : ∀ i : I, ∃ x : I → ℚ,
      (∀ k, 0 ≤ x k) ∧ 0 < x i ∧ (∀ j, j ≠ i → R x j ≤ 0) ∧
      ∀ j ∈ s, j ≠ i → R x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      refine ⟨fun k => if k = i then 1 else 0, ?_, by simp, ?_, by simp⟩
      · intro k
        by_cases e : k = i <;> simp [e]
      · intro j h
        simpa [R, ite_mul] using hoff i j h
    | @insert p s hp ih =>
      intro i
      obtain ⟨u, hu, hup, huo, huz⟩ := ih p
      by_cases e : i = p
      · subst i
        refine ⟨u, hu, hup, huo, ?_⟩
        intro j hj hne
        exact huz j ((Finset.mem_insert.mp hj).resolve_left hne) hne
      · obtain ⟨x, hx, hxi, hxo, hxz⟩ := ih i
        let d := R u p
        let t := -R x p
        have hd : 0 < d := pos p u hu hup huo
        have ht : 0 ≤ t := neg_nonneg.mpr (hxo p (Ne.symm e))
        let w (k : I) := d * x k + t * u k
        have hw (j : I) : R w j = d * R x j + t * R u j := by
          simp only [w, R, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
        have hwp : R w p = 0 := by
          rw [hw]
          dsimp [t, d]
          ring
        refine ⟨w, fun k => add_nonneg (mul_nonneg hd.le (hx k))
          (mul_nonneg ht (hu k)), add_pos_of_pos_of_nonneg (mul_pos hd hxi)
          (mul_nonneg ht (hu i)), ?_, ?_⟩
        · intro j hji
          by_cases ej : j = p
          · subst j
            exact hwp.le
          · rw [hw]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le (hxo j hji))
              (mul_nonpos_of_nonneg_of_nonpos ht (huo j ej))
        · intro j hj hji
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hwp
          · have hjp : j ≠ p := fun h => hp (h ▸ hj)
            rw [hw, hxz j hj hji, huz j hj hjp]
            ring
  choose x hx hi ho hz using elim Finset.univ
  have hd (i : I) := pos i (x i) (hx i) (hi i) (ho i)
  let C : Matrix I I ℚ := fun i k => (R (x i) i)⁻¹ * x i k
  refine ⟨C, fun i k => mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i k), ?_⟩
  ext i j
  calc
    (C * D) i j = (R (x i) i)⁻¹ * R (x i) j := by
      change (∑ k, ((R (x i) i)⁻¹ * x i k) * D k j) =
        (R (x i) i)⁻¹ * ∑ k, x i k * D k j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = (1 : Matrix I I ℚ) i j := by
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [h, hz i j (Finset.mem_univ _) (Ne.symm h)]

private theorem pool_induce_entry {U V : Type} [Fintype U] [Fintype V]
    (r : V → V → Prop) (g : U ↪ V) (i j : U) :
    poolingMatrix r (g i) (g j) ≤ poolingMatrix (fun a b => r (g a) (g b)) i j := by
  classical
  let s (a b : U) := r (g a) (g b)
  change poolingMatrix r (g i) (g j) ≤ poolingMatrix s i j
  by_cases e : r (g i) (g j)
  · have es : s i j := e
    simp [poolingMatrix, e, es]
  have es : ¬ s i j := e
  have mono (h : j ∈ secondNeighbors s i) : g j ∈ secondNeighbors r (g i) := by
    obtain ⟨hne, _, u, ha, hb⟩ := (template_mem_secondNeighbors _ _ _).mp h
    exact (template_mem_secondNeighbors _ _ _).mpr
      ⟨fun he => hne (g.injective he), e, g u, ha, hb⟩
  by_cases h : j ∈ secondNeighbors s i
  · simp [poolingMatrix, e, es, h, mono h]
  · by_cases h' : g j ∈ secondNeighbors r (g i) <;> simp [poolingMatrix, e, es, h, h']

private theorem pool_extend_row {U V : Type} [Fintype U] [Fintype V]
    (r : V → V → Prop) (g : U ↪ V)
    (hc : poolCert (poolingMatrix (fun i j => r (g i) (g j)))) :
    ∃ y : V → ℚ, (∀ a, 0 ≤ y a) ∧ (∃ a, 0 < y a) ∧
      ∀ j : U, (∑ a, y a * poolingMatrix r a (g j)) ≤ 0 := by
  classical
  obtain ⟨v, h0, ⟨i, hi⟩, hv⟩ := hc
  let p (a : V) (b : U) := if g b = a then v b else 0
  let y (a : V) := ∑ b, p a b
  have nn (a : V) (b : U) : 0 ≤ p a b := by
    by_cases e : g b = a <;> simp [p, e, h0]
  have mass (f : V → ℚ) : (∑ a, y a * f a) = ∑ b, v b * f (g b) := by
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [p, ite_mul]
  refine ⟨y, fun a => Finset.sum_nonneg fun b _ => nn a b, ⟨g i, ?_⟩, ?_⟩
  · have h := Finset.single_le_sum (fun b _ => nn (g i) b) (Finset.mem_univ i)
    exact hi.trans_le (by simpa only [p, if_pos rfl, y] using h)
  · intro j
    rw [mass (fun a => poolingMatrix r a (g j))]
    exact (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (pool_induce_entry r g b j) (h0 b)).trans (hv j)

theorem pool_cert_of_no_induced_inverse {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) (hn : poolNoInducedInverse r) :
    poolCert (poolingMatrix r) := by
  classical
  suffices H : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop),
      Fintype.card W = n → IsOriented s → poolNoInducedInverse s →
        poolCert (poolingMatrix s) from H _ V r rfl hr hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W instW neW s hcard hs hfree
    rcases subsingleton_or_nontrivial W with ht | ht
    · letI : Subsingleton W := ht
      obtain ⟨a⟩ := neW
      refine ⟨fun _ => 1, fun _ => zero_le_one, ⟨a, zero_lt_one⟩, ?_⟩
      intro j
      apply Finset.sum_nonpos
      intro i _
      have e : ¬ s i j := fun hij =>
        hs.loopless i (by simpa only [Subsingleton.elim j i] using hij)
      by_cases h : j ∈ secondNeighbors s i <;> simp [poolingMatrix, e, h]
    · letI : Nontrivial W := ht
      have rows (z : W) : ∃ y : W → ℚ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
          ∀ j, j ≠ z → (∑ i, y i * poolingMatrix s i j) ≤ 0 := by
        let T := {i : W // i ≠ z}
        obtain ⟨a, ha⟩ := exists_ne z
        letI : Nonempty T := ⟨⟨a, ha⟩⟩
        let g : T ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
        have hns : ¬ Function.Surjective g := by
          intro h
          obtain ⟨k, hk⟩ := h z
          exact k.2 hk
        have small : Fintype.card T < n := by
          rw [← hcard]
          first
          | exact Fintype.card_lt_of_injective_not_surjective g g.injective hns
          | exact Fintype.card_lt_of_injective_not_surjective g.injective hns
          | change Fintype.card {i : W // i ≠ z} < Fintype.card W
            have hz : ¬ z ≠ z := by simp
            exact?
        have hsub : poolNoInducedInverse (fun i j : T => s (g i) (g j)) := by
          intro U _ _ f
          exact hfree U (f.trans g)
        have hor : IsOriented (fun i j : T => s (g i) (g j)) :=
          ⟨fun i => hs.loopless _, fun {_ _} h => hs.asymmetric h⟩
        have hc := ih _ small T _ rfl hor hsub
        obtain ⟨y, hy, hp, hj⟩ := pool_extend_row s g hc
        exact ⟨y, hy, hp, fun j h => hj (⟨j, h⟩ : T)⟩
      choose y hy hp ho using rows
      let Y : Matrix W W ℚ := y
      let M := poolingMatrix s
      by_contra hnone
      have hnD : ¬ poolCert (Y * M) := by
        rintro ⟨x, hx, ⟨z, hz⟩, hc⟩
        obtain ⟨i, hi⟩ := hp z
        let X : Matrix Unit W ℚ := fun _ k => x k
        have nn (k j : W) : 0 ≤ x k * Y k j := mul_nonneg (hx k) (hy k j)
        apply hnone
        refine ⟨(X * Y) (), fun j => Finset.sum_nonneg fun k _ => nn k j, ⟨i, ?_⟩, ?_⟩
        · exact lt_of_lt_of_le (mul_pos hz hi)
            (Finset.single_le_sum (fun k _ => nn k i) (Finset.mem_univ z))
        · intro j
          change ((X * Y) * M) () j ≤ 0
          rw [Matrix.mul_assoc]
          exact hc j
      obtain ⟨C, hC, hCD⟩ := pool_left_inverse (Y * M) ho hnD
      have hL : (C * Y) * M = 1 := by rw [Matrix.mul_assoc, hCD]
      apply hfree W (Function.Embedding.refl W)
      exact ⟨C * Y, fun i j => Finset.sum_nonneg fun k _ =>
        mul_nonneg (hC i k) (hy k j), hL, mul_eq_one_comm.mp hL⟩

private theorem pool_weighted_gap {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) (w : V → ℚ) :
    (∑ j, poolingMatrix r i j * w j) =
      (∑ j ∈ firstNeighbors r i, w j) - ∑ j ∈ secondNeighbors r i, w j := by
  classical
  have hf (s : Finset V) :
      (∑ j ∈ s, w j) = ∑ j : V, if j ∈ s then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [← Finset.sum_filter, he]
  rw [hf (firstNeighbors r i), hf (secondNeighbors r i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r i j
  · have hs : j ∉ secondNeighbors r i :=
      fun hs => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 h
    simp [poolingMatrix, firstNeighbors, h, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;> simp [poolingMatrix, firstNeighbors, h, hs]

theorem pool_good_of_no_induced_inverse {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) (hn : poolNoInducedInverse r) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  classical
  obtain ⟨x, hx, ⟨i, hi⟩, hc⟩ := pool_cert_of_no_induced_inverse r hr hn
  by_contra! hbad
  let X : Matrix Unit V ℚ := fun _ k => x k
  let E : Matrix V Unit ℚ := fun _ _ => 1
  have hrow (k : V) : 0 < (poolingMatrix r * E) k () := by
    change 0 < ∑ j, poolingMatrix r k j * (1 : ℚ)
    rw [pool_weighted_gap r k (fun _ => 1)]
    have hk : ((secondNeighbors r k).card : ℚ) < ((firstNeighbors r k).card : ℚ) := by
      exact_mod_cast hbad k
    simpa using sub_pos.mpr hk
  have hpos : 0 < (X * (poolingMatrix r * E)) () () :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hx k) (hrow k).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hrow i)⟩
  rw [← Matrix.mul_assoc] at hpos
  have hle : ((X * poolingMatrix r) * E) () () ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k) zero_le_one
  exact (not_lt_of_ge hle) hpos



end Problem
