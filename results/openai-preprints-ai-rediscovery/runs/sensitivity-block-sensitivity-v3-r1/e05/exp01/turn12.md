```lean
namespace SyndromeCut
noncomputable section

variable {I : Type} [Fintype I]

def shift (a x : I → Bool) : I → Bool := fun i => Bool.xor (a i) (x i)

def shiftEquiv (a : I → Bool) : Equiv.Perm (I → Bool) where
  toFun := shift a
  invFun := shift a
  left_inv x := by
    funext i
    change Bool.xor (a i) (Bool.xor (a i) (x i)) = x i
    cases a i <;> cases x i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (a i) (Bool.xor (a i) (x i)) = x i
    cases a i <;> cases x i <;> rfl

def signBit (b x : Bool) : ℝ := if b && x then -1 else 1

def chi (b x : I → Bool) : ℝ := ∏ i, signBit (b i) (x i)

theorem chi_shift_right (b a x : I → Bool) :
    chi b (shift a x) = chi b a * chi b x := by
  classical
  unfold chi
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change signBit (b i) (Bool.xor (a i) (x i)) =
    signBit (b i) (a i) * signBit (b i) (x i)
  cases b i <;> cases a i <;> cases x i <;> norm_num [signBit]

theorem chi_comm (b x : I → Bool) : chi b x = chi x b := by
  classical
  apply Finset.prod_congr rfl
  intro i _
  cases b i <;> cases x i <;> rfl

theorem chi_shift_left (a b x : I → Bool) :
    chi (shift a b) x = chi a x * chi b x := by
  rw [chi_comm (shift a b) x, chi_shift_right, chi_comm x a, chi_comm x b]

def unitWord (i : I) : I → Bool := by
  classical
  exact fun j => decide (j = i)

theorem chi_unit (i : I) (x : I → Bool) :
    chi (unitWord i) x = if x i then -1 else 1 := by
  classical
  unfold chi
  rw [Finset.prod_eq_single i]
  · simp [unitWord, signBit]
  · intro j _ hji
    simp [unitWord, signBit, hji]
  · simp

theorem chi_sum (x : I → Bool) :
    (∑ b : I → Bool, chi b x) =
      if x = (fun _ => false) then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  by_cases hx : x = (fun _ => false)
  · subst x
    simp [chi, signBit]
  simp only [hx, ite_false]
  obtain ⟨i, hi⟩ : ∃ i, x i = true := by
    by_contra hn
    apply hx
    funext j
    exact Bool.eq_false_iff.mpr (fun hj => hn ⟨j,hj⟩)
  have h := Equiv.sum_comp (shiftEquiv (unitWord i)) (fun b => chi b x)
  change (∑ b, chi (shift (unitWord i) b) x) = ∑ b, chi b x at h
  simp [chi_shift_left, chi_unit, hi] at h
  linarith

theorem chi_kernel (x z : I → Bool) :
    (∑ b : I → Bool, chi b x * chi b z) =
      if x = z then (Fintype.card (I → Bool) : ℝ) else 0 := by
  classical
  simp_rw [← chi_shift_right]
  rw [chi_sum]
  have h : shift x z = (fun _ => false) ↔ x = z := by
    constructor
    · intro he
      funext i
      have hi := congrFun he i
      change Bool.xor (x i) (z i) = false at hi
      simpa using hi
    · rintro rfl
      funext i
      change Bool.xor (x i) (x i) = false
      cases x i <;> rfl
  simp only [h]

def hat (f : (I → Bool) → ℝ) (b : I → Bool) : ℝ := ∑ x, f x * chi b x

theorem inversion (f : (I → Bool) → ℝ) (z : I → Bool) :
    ∑ b, hat f b * chi b z = Fintype.card (I → Bool) * f z := by
  classical
  unfold hat
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, chi_kernel]
  simp [mul_comm]

theorem parseval (f h : (I → Bool) → ℝ) :
    ∑ b, hat f b * hat h b = Fintype.card (I → Bool) * ∑ z, f z * h z := by
  classical
  calc
    ∑ b, hat f b * hat h b = ∑ b, ∑ z, hat f b * (h z * chi b z) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.mul_sum _ _ _
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have term (b : I → Bool) :
          hat f b * (h z * chi b z) = (hat f b * chi b z) * h z := by ring
      simp_rw [term]
      rw [← Finset.sum_mul, inversion, mul_assoc]

theorem hat_shift (f : (I → Bool) → ℝ) (a b : I → Bool) :
    hat (fun z => f (shift a z)) b = chi b a * hat f b := by
  classical
  have e := Equiv.sum_comp (shiftEquiv a) (fun z => f (shift a z) * chi b z)
  change (∑ z, f (shift a (shift a z)) * chi b (shift a z)) =
    hat (fun z => f (shift a z)) b at e
  rw [← e, hat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have inv : shift a (shift a z) = z := (shiftEquiv a).left_inv z
  rw [inv, chi_shift_right]
  ring

def lap (m f : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ a, m a * (f x - f (shift a x))

def rate (m : (I → Bool) → ℝ) (b : I → Bool) : ℝ :=
  ∑ a, m a * (1 - chi b a)

theorem hat_lap (m f : (I → Bool) → ℝ) (b : I → Bool) :
    hat (lap m f) b = rate m b * hat f b := by
  classical
  calc
    hat (lap m f) b =
        ∑ a, m a * (hat f b - hat (fun x => f (shift a x)) b) := by
      unfold hat lap
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [rate, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [hat_shift]
      ring

theorem chi_cases (b a : I → Bool) : chi b a = 1 ∨ chi b a = -1 := by
  have hzero : shift a a = (fun _ => false) := by
    funext i
    change Bool.xor (a i) (a i) = false
    cases a i <;> rfl
  have he := chi_shift_right b a a
  rw [hzero] at he
  have h1 : chi b (fun _ => false) = 1 := by simp [chi, signBit]
  rw [h1] at he
  have h : (chi b a - 1) * (chi b a + 1) = 0 := by nlinarith only [he]
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

def cut (m : (I → Bool) → ℝ) (b : I → Bool) : ℝ := by
  classical
  exact ∑ a, if chi b a = -1 then m a else 0

theorem rate_eq (m : (I → Bool) → ℝ) (b : I → Bool) :
    rate m b = 2 * cut m b := by
  classical
  unfold rate cut
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rcases chi_cases b a with h | h <;> norm_num [h] <;> ring

theorem rate_nonneg (m : (I → Bool) → ℝ) (hm : ∀ a, 0 ≤ m a) (b : I → Bool) :
    0 ≤ rate m b := by
  classical
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg (hm a)
  rcases chi_cases b a with h | h <;> norm_num [h]

theorem cheap_mode (m f : (I → Bool) → ℝ) (hm : ∀ a, 0 ≤ m a) (K : ℝ)
    (hpos : 0 < ∑ x, f x * lap m f x)
    (hbound : ∑ x, (lap m f x)^2 ≤ K * ∑ x, f x * lap m f x) :
    ∃ b, 0 < rate m b ∧ hat f b ≠ 0 ∧ rate m b ≤ K := by
  classical
  let w (b : I → Bool) := rate m b * (hat f b)^2
  have nn (b) : 0 ≤ w b := mul_nonneg (rate_nonneg m hm b) (sq_nonneg _)
  have hs : ∑ b, w b = Fintype.card (I → Bool) * ∑ x, f x * lap m f x := by
    rw [← parseval f (lap m f)]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [w]
    rw [hat_lap]
    ring
  have hs2 : ∑ b, rate m b * w b =
      Fintype.card (I → Bool) * ∑ x, (lap m f x)^2 := by
    calc
      ∑ b, rate m b * w b = ∑ b, hat (lap m f) b * hat (lap m f) b := by
        apply Finset.sum_congr rfl
        intro b _
        dsimp [w]
        rw [hat_lap]
        ring
      _ = _ := by simpa only [pow_two] using parseval (lap m f) (lap m f)
  have hN : (0 : ℝ) < Fintype.card (I → Bool) := by exact_mod_cast Fintype.card_pos
  have pos : 0 < ∑ b, w b := hs.symm ▸ mul_pos hN hpos
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! hall
    exact (not_lt_of_ge (Finset.sum_nonpos fun b _ => hall b)) pos
  by_contra hn
  have gt (b) (hp : 0 < w b) : K < rate m b := by
    apply lt_of_not_ge
    intro hk
    apply hn
    refine ⟨b, ?_, ?_, hk⟩
    · apply lt_of_le_of_ne (rate_nonneg m hm b)
      intro h
      simp [w, ← h] at hp
    · intro h
      simp [w, h] at hp
  have strict : K * ∑ b, w b < ∑ b, rate m b * w b := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro b _
      by_cases he : w b = 0
      · simp [he]
      · exact mul_le_mul_of_nonneg_right (gt b (lt_of_le_of_ne (nn b) (Ne.symm he))).le (nn b)
    · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (gt j hj) hj⟩
  rw [hs, hs2] at strict
  have upper := mul_le_mul_of_nonneg_left hbound hN.le
  nlinarith only [upper, strict]

def flag (g : (I → Bool) → Bool) (x : I → Bool) : ℝ := if g x then 1 else 0

def load (m : (I → Bool) → ℝ) (g : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ a, if g (shift a x) = g x then 0 else m a

theorem lap_flag (m : (I → Bool) → ℝ) (g : (I → Bool) → Bool) (x : I → Bool) :
    lap m (flag g) x = (if g x then 1 else -1) * load m g x := by
  classical
  unfold lap load
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases hx : g x <;> cases ha : g (shift a x) <;> simp [flag, hx, ha]

theorem sum_lap (m f : (I → Bool) → ℝ) : ∑ x, lap m f x = 0 := by
  classical
  unfold lap
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have e := Equiv.sum_comp (shiftEquiv a) f
  change (∑ x, f (shift a x)) = ∑ x, f x at e
  rw [e, sub_self, mul_zero]

theorem cheap_hyperplane (m : (I → Bool) → ℝ) (g : (I → Bool) → Bool)
    (hm : ∀ a, 0 ≤ m a) (u₀ u₁ : ℝ)
    (cap : ∀ x, load m g x ≤ if g x then u₁ else u₀)
    (edge : ∃ x, g x = true ∧ 0 < load m g x) :
    ∃ b, 0 < cut m b ∧ hat (flag g) b ≠ 0 ∧ 2 * cut m b ≤ u₀ + u₁ := by
  classical
  have nn x : 0 ≤ load m g x := by
    apply Finset.sum_nonneg
    intro a _
    split <;> simp [hm]
  have nonneg x : 0 ≤ flag g x * lap m (flag g) x := by
    cases h : g x <;> simp [lap_flag, flag, h, nn]
  obtain ⟨j, hj, hjp⟩ := edge
  have jp : 0 < flag g j * lap m (flag g) j := by
    simpa [lap_flag, flag, hj] using hjp
  have pos := lt_of_lt_of_le jp (Finset.single_le_sum (fun x _ => nonneg x) (Finset.mem_univ j))
  have point (x) : (lap m (flag g) x)^2 ≤
      (u₀ + u₁) * (flag g x * lap m (flag g) x) - u₀ * lap m (flag g) x := by
    have hc := cap x
    cases h : g x <;> simp [lap_flag, flag, h] at hc ⊢ <;>
      nlinarith only [mul_nonneg (nn x) (sub_nonneg.mpr hc)]
  have bound : ∑ x, (lap m (flag g) x)^2 ≤
      (u₀ + u₁) * ∑ x, flag g x * lap m (flag g) x := by
    calc
      _ ≤ _ := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => point x)
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_lap]; ring
  obtain ⟨b, hb, hf, hk⟩ := cheap_mode m (flag g) hm (u₀+u₁) pos bound
  rw [rate_eq] at hb hk
  exact ⟨b, by linarith only [hb], hf, hk⟩

end
end SyndromeCut
```
