```lean
theorem lxOrbit_degree_budget {α ι : Type*} [Fintype α] [Nonempty α]
    [Fintype ι] (v : α → ι → Bool) (t d : ℕ)
    (htoggle : ∀ i, ∃ e : α ≃ α, ∀ a, v (e a) i = !(v a i))
    (hdeg : ∀ a, (∑ i, (if v a i then 1 else 0 : ℕ)) + t ≤ d) :
    Fintype.card ι + 2*t ≤ 2*d := by
  classical
  let w (a : α) (i : ι) : ℕ := if v a i then 1 else 0
  have col (i : ι) : 2 * (∑ a, w a i) = Fintype.card α := by
    obtain ⟨e, he⟩ := htoggle i
    calc
      _ = (∑ a, w (e a) i) + ∑ a, w a i := by
        rw [e.sum_comp (fun a => w a i), two_mul]
      _ = ∑ a, (w (e a) i + w a i) := Finset.sum_add_distrib.symm
      _ = ∑ _ : α, 1 := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [w]
        rw [he]
        cases v a i <;> decide
      _ = _ := by simp
  have total : 2 * (∑ a, ∑ i, w a i) = Fintype.card ι * Fintype.card α := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [col]
    simp
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (a : α) _ => hdeg a)
  change (∑ a : α, ((∑ i, w a i) + t)) ≤ ∑ _ : α, d at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  by_contra! hn
  have bad := Nat.mul_lt_mul_of_pos_right hn (Fintype.card_pos (α := α))
  nlinarith only [bad, h, total]

theorem lxParity_descent (b s d t h ρ m B K : ℝ)
    (hb : 4 ≤ b) (hs : 0 ≤ s) (hsb : s ≤ b) (ht : 0 ≤ t)
    (hd : s + 2*t ≤ 2*d) (hh : 0 ≤ h) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hr : ρ = h*m) (hK : 1 ≤ K)
    (hB : B ≤ s*ρ + h*K*t*Real.sqrt ((b-s)*m)) :
    B ≤ Real.sqrt h * K * d * Real.sqrt (b*ρ) := by
  have hb0 : 0 ≤ b := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hb2 : (2 : ℝ) ≤ Real.sqrt b := by
    convert Real.sqrt_le_sqrt hb using 1 <;> norm_num
  have hm2 : Real.sqrt m ≤ 1 := by simpa using Real.sqrt_le_sqrt hm1
  have hm : m ≤ Real.sqrt m := calc
    m = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm0).symm
    _ ≤ Real.sqrt m * 1 := mul_le_mul_of_nonneg_left hm2 (Real.sqrt_nonneg _)
    _ = _ := mul_one _
  have hsK : 2 ≤ K * Real.sqrt b :=
    hb2.trans (by simpa using mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg b))
  have hc : s + K*t*Real.sqrt (b-s) ≤ K*d*Real.sqrt b := by
    have h1 := mul_le_mul_of_nonneg_left hsK hs
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_self b hs))
      (mul_nonneg hK0 ht)
    have h3 := mul_le_mul_of_nonneg_right hd (mul_nonneg hK0 (Real.sqrt_nonneg b))
    linarith only [h1,h2,h3]
  rw [hr, Real.sqrt_mul (sub_nonneg.mpr hsb)] at hB
  rw [hr, Real.sqrt_mul hb0, Real.sqrt_mul hh]
  calc
    B ≤ _ := hB
    _ ≤ h * Real.sqrt m * (s + K*t*Real.sqrt (b-s)) := by
      linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg hs hh)]
    _ ≤ h * Real.sqrt m * (K*d*Real.sqrt b) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg hh (Real.sqrt_nonneg _))
    _ = (Real.sqrt h * Real.sqrt h) * Real.sqrt m * (K*d*Real.sqrt b) := by
      rw [Real.mul_self_sqrt hh]
    _ = _ := by ring
```
