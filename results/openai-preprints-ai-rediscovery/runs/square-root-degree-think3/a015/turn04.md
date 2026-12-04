```lean
namespace RouterSeventeen

private abbrev I := Fin 17
private abbrev J := Fin 18

private def mob (k e : J) : ℤ :=
  (-1 : ℤ)^k.val * (-1 : ℤ)^(17-e.val) * ((e.val.choose (17-k.val) : ℕ) : ℤ)

private def newton (v : J → ℤ) (k : J) : ℤ := ∑ e, mob k e * v e

private def raw (v h : J → ℤ) : ℤ :=
  ∑ e, 8 * (2*(e.val : ℤ)-17) * v e + 17 * h e

private def wv (k : J) : ℤ := -8 * (k.val : ℤ) * 2^(17-k.val)
private def wh (k : J) : ℤ := 17 * 2^(17-k.val)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem reconstruction :
    ∀ e : J, (∑ k, wv k * mob k e) = 8*(2*(e.val : ℤ)-17) ∧
      (∑ k, wh k * mob k e) = 17 := by decide

private theorem grid :
    ∀ k : J, (k.val ≤ 9 → (2048 : ℤ) ∣ wv k) ∧
      (k.val ≤ 4 → (2048 : ℤ) ∣ wh k) := by decide

private theorem transpose (w v : J → ℤ) :
    (∑ k, w k * newton v k) = ∑ e, (∑ k, w k * mob k e) * v e := by
  simp only [newton, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- At seventeen selectors the fractional shell optimum exceeds three.
    A full step on the integer Newton grid, however, is already infeasible. -/
theorem integer_shell_screen (v h : J → ℤ)
    (box : ∀ e, |v e| + |h e| ≤ ((17 : ℕ).choose e.val : ℤ))
    (hv : ∀ k : J, 9 < k.val → newton v k = 0)
    (hh : ∀ k : J, 4 < k.val → newton h k = 0) :
    raw v h ≤ 3145728 := by
  have rep : raw v h = (∑ k, wv k * newton v k) + ∑ k, wh k * newton h k := by
    rw [transpose wv v, transpose wh h, ← Finset.sum_add_distrib]
    unfold raw
    exact Finset.sum_congr rfl fun e _ => by rw [(reconstruction e).1, (reconstruction e).2]
  have dvd : (2048 : ℤ) ∣ raw v h := by
    rw [rep]
    apply dvd_add
    · apply Finset.dvd_sum
      intro k _
      by_cases hk : k.val ≤ 9
      · exact dvd_mul_of_dvd_left ((grid k).1 hk) _
      · simp [hv k (by omega)]
    · apply Finset.dvd_sum
      intro k _
      by_cases hk : k.val ≤ 4
      · exact dvd_mul_of_dvd_left ((grid k).2 hk) _
      · simp [hh k (by omega)]
  suffices upper : raw v h < 3147776 by
    obtain ⟨z,hz⟩ := dvd
    omega
  have faces (e : J) :
      v e + h e ≤ ((17 : ℕ).choose e.val : ℤ) ∧
      v e - h e ≤ ((17 : ℕ).choose e.val : ℤ) ∧
      -v e + h e ≤ ((17 : ℕ).choose e.val : ℤ) ∧
      -v e - h e ≤ ((17 : ℕ).choose e.val : ℤ) := by
    have hb := box e
    have h₁ := le_abs_self (v e)
    have h₂ := neg_abs_le (v e)
    have h₃ := le_abs_self (h e)
    have h₄ := neg_abs_le (h e)
    constructor
    · omega
    constructor
    · omega
    constructor <;> omega
  by_contra! bad
  clear box rep dvd
  norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ, newton, mob, raw, Nat.choose,
    J, Fin.val_succ] at faces hv hh bad
  repeat' (match goal with
    | H : _ ∧ _ ⊢ _ => rcases H with ⟨hl,hr⟩)
  linarith

private def size (r : Finset I) : J :=
  ⟨r.card, by have H := Finset.card_le_univ r; simp [I] at H; omega⟩

private def layer (g : Finset I → ℤ) (e : J) : ℤ :=
  ∑ r ∈ (Finset.univ : Finset I).powersetCard e.val, g r

private theorem byLayer (u : J → ℤ) (g : Finset I → ℤ) :
    (∑ e, u e * layer g e) = ∑ r, u (size r) * g r := by
  classical
  calc
    _ = ∑ e : J, ∑ r : Finset I, if size r = e then u e * g r else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [layer, Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext r
      simp [Finset.mem_powersetCard, size, Fin.ext_iff]
    _ = _ := by rw [Finset.sum_comm]; simp

private def sg (r : Finset I) (i : I) : ℤ := if i ∈ r then 1 else -1

private def chi (s r : Finset I) : ℤ := ∏ i ∈ s, sg r i

private def num (g : Finset I → ℤ) (s : Finset I) := ∑ r, g r * chi s r

private theorem fullChi (r : Finset I) :
    chi Finset.univ r = (-1 : ℤ)^(17-r.card) := by
  have hin : (∏ i ∈ r, sg r i) = ∏ _i ∈ r, (1 : ℤ) :=
    Finset.prod_congr rfl fun i hi => by simp [sg,hi]
  have hout : (∏ i ∈ rᶜ, sg r i) = ∏ _i ∈ rᶜ, (-1 : ℤ) :=
    Finset.prod_congr rfl fun i hi => by simp [sg,Finset.mem_compl.mp hi]
  unfold chi
  rw [← Finset.prod_mul_prod_compl r (sg r), hin, hout]
  simp [Finset.card_compl, I]

private theorem faceKernel (c r : Finset I) :
    (∑ t ∈ c.powerset, chi tᶜ r) =
      if c ⊆ r then (2 : ℤ)^c.card * chi Finset.univ r else 0 := by
  have split (t : Finset I) : chi t r * chi tᶜ r = chi Finset.univ r :=
    Finset.prod_mul_prod_compl t (sg r)
  have compl (t : Finset I) : chi tᶜ r = chi t r * chi Finset.univ r := by
    have sq : chi t r * chi t r = 1 := by
      unfold chi
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => by by_cases h : i ∈ r <;> simp [sg,h]
    rw [← split t, ← mul_assoc, sq, one_mul]
  have exp : (∏ i ∈ c, (1 + sg r i)) = ∑ t ∈ c.powerset, chi t r :=
    Finset.prod_one_add c
  simp_rw [compl]
  rw [← Finset.sum_mul, ← exp]
  by_cases hc : c ⊆ r
  · have H : (∏ i ∈ c, (1 + sg r i)) = ∏ _i ∈ c, (2 : ℤ) :=
      Finset.prod_congr rfl fun i hi => by simp [sg,hc hi]
    simp [hc,H]
  · obtain ⟨i,hi,hr⟩ := Finset.not_subset.mp hc
    have H : (∏ i ∈ c, (1 + sg r i)) = 0 := Finset.prod_eq_zero hi (by simp [sg,hr])
    simp [hc,H]

private theorem newton_vanish (g : Finset I → ℤ) (d : ℕ)
    (spec : ∀ s, d < s.card → num g s = 0) (k : J) (hk : d < k.val) :
    newton (layer g) k = 0 := by
  classical
  let U := (Finset.univ : Finset I).powersetCard (17-k.val)
  have face (c : Finset I) (hc : c ∈ U) :
      (∑ r : Finset I, if c ⊆ r then chi Finset.univ r * g r else 0) = 0 := by
    have hc' := (Finset.mem_powersetCard.mp hc).2
    have ht (t : Finset I) (ht : t ∈ c.powerset) : num g tᶜ = 0 := by
      apply spec
      have hh := Finset.card_le_card (Finset.mem_powerset.mp ht)
      have hh' := k.isLt
      rw [Finset.card_compl]
      simp only [I,Fintype.card_fin]
      omega
    have H : (2 : ℤ)^c.card *
        (∑ r : Finset I, if c ⊆ r then chi Finset.univ r * g r else 0) =
          ∑ t ∈ c.powerset, num g tᶜ := by
      rw [Finset.mul_sum]
      unfold num
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum, faceKernel]
      by_cases h : c ⊆ r <;> simp [h] <;> ring
    rw [Finset.sum_eq_zero ht] at H
    exact (mul_eq_zero.mp H).resolve_left (by positivity)
  have point (r : Finset I) : mob k (size r) * g r =
      (-1 : ℤ)^k.val * ∑ c ∈ U, if c ⊆ r then chi Finset.univ r * g r else 0 := by
    have hf : U.filter (fun c => c ⊆ r) = r.powersetCard (17-k.val) := by
      ext c
      simp [U,Finset.mem_powersetCard,and_comm]
    rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul, fullChi]
    dsimp only [mob,size]
    ring
  unfold newton
  rw [byLayer]
  simp_rw [point]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero face, mul_zero]

private def vertex : Finset I ≃ Cube I where
  toFun r i := decide (i ∉ r)
  invFun x := Finset.univ.filter fun i => x i = false
  left_inv r := by ext i; simp
  right_inv x := by funext i; cases h : x i <;> simp [h]

private theorem normal (g : Cube I → ℤ) (s : Finset I) :
    fourierCoeff (fun x => (g x : ℝ)) s = (num (fun r => g (vertex r)) s : ℝ)/131072 := by
  classical
  have hc : Fintype.card (Cube I) = 131072 := by norm_num [Cube,I,Fintype.card_pi]
  have hχ (r : Finset I) : (chi s r : ℝ) = character s (vertex r) := by
    simp only [chi, Int.cast_prod, character]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ r <;> simp [sg,vertex,sign,hi]
  rw [coeffAvg (inferInstance : Fintype (Cube I)), average, hc,
    ← vertex.sum_comp (fun x => (g x : ℝ) * character s x)]
  simp only [num,Int.cast_sum,Int.cast_mul,hχ]
  push_cast
  ring

private theorem fromDegree (g : Cube I → ℤ) (d : ℕ)
    (hd : fourierDegree (fun x => (g x : ℝ)) ≤ d) :
    ∀ k : J, d < k.val → newton (layer (fun r => g (vertex r))) k = 0 := by
  apply newton_vanish
  intro s hs
  by_contra hn
  have hc : fourierCoeff (fun x => (g x : ℝ)) s ≠ 0 := by
    rw [normal]
    exact div_ne_zero (by exact_mod_cast hn) (by norm_num)
  have H : s.card ≤ fourierDegree (fun x => (g x : ℝ)) :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  omega

private theorem firstMoment (g : Cube I → ℤ) :
    (131072 : ℝ) * singletonSum (fun x => (g x : ℝ)) =
      ((∑ e : J, (2*(e.val : ℤ)-17) * layer (fun r => g (vertex r)) e : ℤ) : ℝ) := by
  have localSum (r : Finset I) : (∑ i : I, chi {i} r) = 2*(r.card : ℤ)-17 := by
    have pt (i : I) : chi {i} r = (if i ∈ r then (2 : ℤ) else 0)-1 := by
      by_cases hi : i ∈ r <;> simp [chi,sg,hi]
    simp_rw [pt]
    simp [Finset.sum_sub_distrib, ← Finset.sum_filter, nsmul_eq_mul, I] <;> ring
  have H : (∑ i : I, num (fun r => g (vertex r)) {i}) =
      ∑ e : J, (2*(e.val : ℤ)-17) * layer (fun r => g (vertex r)) e := by
    rw [byLayer]
    unfold num
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum, localSum]
    change _ = (2*(r.card : ℤ)-17) * _
    ring
  rw [← H]
  unfold singletonSum
  simp_rw [normal]
  rw [← Finset.sum_div, Int.cast_sum]
  ring

private theorem zerothMoment (g : Cube I → ℤ) :
    (131072 : ℝ) * average (fun x => (g x : ℝ)) =
      ((∑ e : J, layer (fun r => g (vertex r)) e : ℤ) : ℝ) := by
  have H := byLayer (fun _ => 1) (fun r => g (vertex r))
  simp only [one_mul] at H
  have HC := normal g ∅
  rw [coeffAvg (inferInstance : Fintype (Cube I))] at HC
  simp only [character,Finset.prod_empty,mul_one,num,chi] at HC
  rw [H,HC]
  ring

/-- No disjoint integer terminal/router pair on seventeen selectors can
    yield a strict degree-nine seed with a balanced quintic of gain 17/8. -/
theorem seventeen_selector_bound (v h : Cube (Fin 17) → ℤ)
    (disj : ∀ x, |v x| + |h x| ≤ 1)
    (dv : fourierDegree (fun x => (v x : ℝ)) ≤ 9)
    (dh : fourierDegree (fun x => (h x : ℝ)) ≤ 4) :
    singletonSum (fun x => (v x : ℝ)) + (17/8)*average (fun x => (h x : ℝ)) ≤ 3 := by
  let V := layer (fun r => v (vertex r))
  let H := layer (fun r => h (vertex r))
  have box (e : J) : |V e| + |H e| ≤ ((17 : ℕ).choose e.val : ℤ) := by
    let T := (Finset.univ : Finset I).powersetCard e.val
    calc
      _ ≤ (∑ r ∈ T, |v (vertex r)|) + ∑ r ∈ T, |h (vertex r)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ r ∈ T, (|v (vertex r)| + |h (vertex r)|) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _r ∈ T, (1 : ℤ) := Finset.sum_le_sum fun r _ => disj _
      _ = _ := by simp [T,Finset.card_powersetCard,I]
  have bound := integer_shell_screen V H box (fromDegree v 9 dv) (fromDegree h 4 dh)
  have re : raw V H = 8*(∑ e : J, (2*(e.val : ℤ)-17)*V e) + 17*∑ e : J, H e := by
    simp only [raw, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [re] at bound
  have br : (8 : ℝ)*((∑ e : J, (2*(e.val : ℤ)-17)*V e : ℤ) : ℝ) +
      17*((∑ e : J, H e : ℤ) : ℝ) ≤ 3145728 := by exact_mod_cast bound
  linarith only [br, firstMoment v, zerothMoment h]

end RouterSeventeen
```
