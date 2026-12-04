```lean
namespace GraphLift

def point {ι : Type*} (t : Bool) (x : Cube ι) : Cube (Option ι)
  | none => t
  | some i => if t then !(x i) else x i

def pointEquiv (ι : Type*) : (Bool × Cube ι) ≃ Cube (Option ι) where
  toFun p := point p.1 p.2
  invFun x := (x none, fun i => if x none then !(x (some i)) else x (some i))
  left_inv := by
    rintro ⟨t, x⟩
    cases t <;> simp [point]
  right_inv := by
    intro x
    funext j
    cases j with
    | none => rfl
    | some i => cases ht : x none <;> simp [point, ht]

noncomputable def lift {ι : Type*} (h : Cube ι → ℝ) (x : Cube (Option ι)) : ℝ :=
  sign (x none) * h (((pointEquiv ι).symm x).2)

theorem lift_point {ι : Type*} (h : Cube ι → ℝ) (t : Bool) (x : Cube ι) :
    lift h (point t x) = sign t * h x := by
  change sign t * h (((pointEquiv ι).symm (pointEquiv ι (t, x))).2) = _
  rw [Equiv.symm_apply_apply]

theorem lift_boolean {ι : Type*} {h : Cube ι → ℝ} (hb : IsBoolean h) :
    IsBoolean (lift h) := by
  intro x
  rcases hb (((pointEquiv ι).symm x).2) with hy | hy <;>
    cases hx : x none <;> simp [lift, sign, hx, hy]

private theorem average_irrel {α : Type*} (g : α → ℝ) {u v : Fintype α} :
    @average α u g = @average α v g := by
  rw [Subsingleton.elim u v]

theorem average_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube (Option ι) → ℝ) :
    average g = (average (fun x => g (point false x)) +
      average (fun x => g (point true x))) / 2 := by
  have hc : Fintype.card (Cube (Option ι)) = 2 * Fintype.card (Cube ι) := by
    simpa using Fintype.card_congr (pointEquiv ι).symm
  have hs : (∑ x, g x) = (∑ x, g (point false x)) + (∑ x, g (point true x)) := by
    rw [← (pointEquiv ι).sum_comp g, Fintype.sum_prod_type]
    simp [pointEquiv, add_comm]
  unfold average
  rw [hc, hs]
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
  ring

theorem average_scale {α : Type*} [Fintype α] (a : ℝ) (g : α → ℝ) :
    average (fun x => a * g x) = a * average g := by
  unfold average
  rw [← Finset.mul_sum]
  ring

def dataEmb (ι : Type*) : ι ↪ Option ι := ⟨some, fun _ _ h => Option.some.inj h⟩

def data {ι : Type*} (s : Finset ι) : Finset (Option ι) := s.map (dataEmb ι)

theorem none_not_data {ι : Type*} (s : Finset ι) : none ∉ data s := by
  intro h
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp h
  change some i = none at he
  cases he

theorem char_data_point {ι : Type*} (s : Finset ι) (t : Bool) (x : Cube ι) :
    character (data s) (point t x) = sign t ^ s.card * character s x := by
  have hi (i : ι) : sign (point t x (some i)) = sign t * sign (x i) := by
    cases t <;> cases hx : x i <;> norm_num [point, sign, hx]
  simp only [data, character, Finset.prod_map]
  change (∏ i ∈ s, sign (point t x (some i))) = _
  simp [hi, Finset.prod_mul_distrib]

theorem char_sel_point {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : Bool) (x : Cube ι) :
    character (insert none (data s)) (point t x) =
      sign t * (sign t ^ s.card * character s x) := by
  unfold character
  rw [Finset.prod_insert (none_not_data s)]
  exact congrArg (fun z => sign t * z) (char_data_point s t x)

private theorem coeff_from {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (q : Finset (Option ι)) (s : Finset ι) (a : ℝ)
    (hs : ∀ t x, character q (point t x) = (if t then a else 1) * character s x) :
    fourierCoeff (lift h) q = (1 - a) / 2 * fourierCoeff h s := by
  classical
  let g (x : Cube (Option ι)) := lift h x * character q x
  unfold fourierCoeff
  calc
    _ = (average (fun x => g (point false x)) +
          average (fun x => g (point true x))) / 2 :=
      (average_irrel g).trans (average_point (ι := ι) g)
    _ = _ := by
      dsimp only [g]
      simp_rw [lift_point, hs]
      change (average (fun x => (1 : ℝ) * h x * (1 * character s x)) +
        average (fun x => -1 * h x * (a * character s x))) / 2 = _
      have he (x : Cube ι) : -1 * h x * (a * character s x) =
          -a * (h x * character s x) := by ring
      simp only [one_mul, he]
      rw [average_scale (-a)]
      ring

theorem coeff_data {ι : Type*} [Fintype ι] (h : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (lift h) (data s) =
      (1 - (-1 : ℝ) ^ s.card) / 2 * fourierCoeff h s := by
  apply coeff_from
  intro t x
  rw [char_data_point]
  cases t <;> simp [sign]

theorem coeff_selector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (lift h) (insert none (data s)) =
      (1 + (-1 : ℝ) ^ s.card) / 2 * fourierCoeff h s := by
  rw [← sub_neg_eq_add]
  apply coeff_from
  intro t x
  rw [char_sel_point]
  cases t <;> simp [sign]

theorem lift_balanced {ι : Type*} [Fintype ι] (h : Cube ι → ℝ) :
    fourierCoeff (lift h) ∅ = 0 := by
  simpa [data] using coeff_data h ∅

theorem lift_singletonSum {ι : Type*} [Fintype ι] (h : Cube ι → ℝ) :
    singletonSum (lift h) = fourierCoeff h ∅ + singletonSum h := by
  classical
  have hs : fourierCoeff (lift h) {none} = fourierCoeff h ∅ := by
    have e := coeff_selector h (∅ : Finset ι)
    norm_num [data] at e
    exact e
  have hi (i : ι) : fourierCoeff (lift h) {some i} = fourierCoeff h {i} := by
    have e := coeff_data h {i}
    norm_num [data, dataEmb] at e
    exact e
  calc
    _ = fourierCoeff (lift h) {none} + ∑ i : ι, fourierCoeff (lift h) {some i} :=
      Fintype.sum_option _
    _ = _ := by simp only [hs, hi, singletonSum]

private theorem data_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) :
    data (insert i s) = insert (some i) (data s) := by
  unfold data
  rw [Finset.map_insert]
  <;> rfl

private theorem selector_card {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    (insert none (data s)).card = s.card + 1 := by
  rw [Finset.card_insert_of_notMem (none_not_data s)]
  simp [data]

private theorem cases_data {ι : Type*} [DecidableEq ι] (q : Finset (Option ι)) :
    ∃ s : Finset ι, q = data s ∨ q = insert none (data s) := by
  induction q using Finset.induction_on with
  | empty => exact ⟨∅, Or.inl (by simp [data])⟩
  | @insert j q _ ih =>
    obtain ⟨s, h | h⟩ := ih
    · subst q
      cases j with
      | none => exact ⟨s, Or.inr rfl⟩
      | some i => exact ⟨insert i s, Or.inl (data_insert s i).symm⟩
    · subst q
      cases j with
      | none => exact ⟨s, Or.inr (by simp)⟩
      | some i =>
        exact ⟨insert i s, Or.inr (by rw [data_insert, Finset.insert_comm])⟩

private theorem card_le_degree {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (s : Finset ι) (hn : fourierCoeff h s ≠ 0) : s.card ≤ fourierDegree h := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

theorem lift_degree_odd_cap {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    {d : ℕ} (hod : Odd d) (hd : fourierDegree h ≤ d) : fourierDegree (lift h) ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro q hq
  have hn := (Finset.mem_filter.mp hq).2
  obtain ⟨s, rfl | rfl⟩ := cases_data q
  · rw [coeff_data] at hn
    have hs : fourierCoeff h s ≠ 0 := fun hz => hn (by rw [hz, mul_zero])
    simpa [data] using (card_le_degree h s hs).trans hd
  · rw [coeff_selector] at hn
    have hs : fourierCoeff h s ≠ 0 := fun hz => hn (by rw [hz, mul_zero])
    have hle := (card_le_degree h s hs).trans hd
    have hne : s.card ≠ d := by
      intro he
      apply hn
      rw [he, hod.neg_one_pow]
      ring
    rw [selector_card]
    omega

theorem degree_le_lift {ι : Type*} [Fintype ι] (h : Cube ι → ℝ) :
    fourierDegree h ≤ fourierDegree (lift h) := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn : fourierCoeff h s ≠ 0 := (Finset.mem_filter.mp hs).2
  rcases Nat.even_or_odd s.card with he | ho
  · have e : fourierCoeff (lift h) (insert none (data s)) = fourierCoeff h s := by
      rw [coeff_selector, he.neg_one_pow]
      ring
    have hl := card_le_degree (lift h) _ (fun hz => hn (e.symm.trans hz))
    rw [selector_card] at hl
    exact (Nat.le_succ _).trans hl
  · have e : fourierCoeff (lift h) (data s) = fourierCoeff h s := by
      rw [coeff_data, ho.neg_one_pow]
      ring
    have hl := card_le_degree (lift h) _ (fun hz => hn (e.symm.trans hz))
    simpa [data] using hl

theorem lift_support_odd {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (q : Finset (Option ι)) (hn : fourierCoeff (lift h) q ≠ 0) : Odd q.card := by
  classical
  obtain ⟨s, rfl | rfl⟩ := cases_data q
  · rcases Nat.even_or_odd s.card with he | ho
    · exfalso
      apply hn
      rw [coeff_data, he.neg_one_pow]
      ring
    · simpa [data] using ho
  · rw [selector_card]
    rcases Nat.even_or_odd s.card with ⟨k, hk⟩ | ho
    · exact ⟨k, by omega⟩
    · exfalso
      apply hn
      rw [coeff_selector, ho.neg_one_pow]
      ring

end GraphLift
```
