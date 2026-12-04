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

theorem average_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Cube (Option ι) → ℝ) :
    average g = (average (fun x => g (point false x)) +
      average (fun x => g (point true x))) / 2 := by
  have hc : Fintype.card (Cube (Option ι)) = 2 * Fintype.card (Cube ι) := by
    simpa using Fintype.card_congr (pointEquiv ι).symm
  have hs : (∑ x, g x) = (∑ x, g (point false x)) + (∑ x, g (point true x)) := by
    rw [← (pointEquiv ι).sum_comp g, Fintype.sum_prod_type]
    simp [Fintype.sum_bool, pointEquiv, add_comm]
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
  exact Option.noConfusion he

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
  unfold fourierCoeff
  rw [average_point]
  simp_rw [lift_point, hs]
  change (average (fun x => (1 : ℝ) * h x * (1 * character s x)) +
    average (fun x => -1 * h x * (a * character s x))) / 2 = _
  have he (x : Cube ι) : -1 * h x * (a * character s x) =
      -a * (h x * character s x) := by ring
  simp only [one_mul, he]
  rw [average_scale]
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

end GraphLift
```
