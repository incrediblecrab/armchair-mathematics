```lean
namespace PrivateBook

def vol (h t : ℕ) : ℕ := ∑ j ∈ Finset.range (t + 1), h.choose j

private theorem step (h t : ℕ) :
    vol h (t+1) = vol h t + h.choose (t+1) := Finset.sum_range_succ _ _

private theorem pascal (h t : ℕ) :
    vol (h+1) (t+1) = vol h (t+1) + vol h t := by
  have zero (n : ℕ) : vol n 0 = 1 := by simp [vol]
  induction t with
  | zero => simp [step, zero, Nat.add_assoc]
  | succ t ih =>
    have h1 := step (h+1) (t+1)
    have h2 := step h (t+1)
    have h3 := step h t
    have h4 := Nat.choose_succ_succ h (t+1)
    simp only [Nat.succ_eq_add_one] at h4
    omega

theorem vol_sq (h t : ℕ) : (vol h t)^2 ≤ 9^t * 2^h := by
  have tilt (n j : ℕ) : (vol n j : ℚ) ≤ 3^j * (4/3 : ℚ)^n := by
    induction n generalizing j with
    | zero =>
      have hz : vol 0 j = 1 := by
        induction j with
        | zero => simp [vol]
        | succ j ih => rw [step, ih]; simp
      simp only [hz, Nat.cast_one, pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
    | succ n ih =>
      cases j with
      | zero =>
        simpa [vol] using (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 4/3) (n := n+1))
      | succ j =>
        rw [pascal, Nat.cast_add]
        calc
          _ ≤ 3^(j+1) * (4/3 : ℚ)^n + 3^j * (4/3 : ℚ)^n :=
            add_le_add (ih (j+1)) (ih j)
          _ = _ := by simp only [pow_succ]; ring
  have square (a : ℚ) (n : ℕ) : (a^n)^2 = (a^2)^n := by
    simp only [← pow_mul, Nat.mul_comm n 2]
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (vol h t : ℚ)) (tilt h t) 2
  have hp : ((4/3 : ℚ)^2)^h ≤ (2:ℚ)^h := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have bound : (vol h t : ℚ)^2 ≤ (9:ℚ)^t * 2^h := calc
    _ ≤ _ := h2
    _ = (9:ℚ)^t * ((4/3 : ℚ)^2)^h := by
      rw [mul_pow, square 3 t, square (4/3) h]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  exact_mod_cast bound

theorem low_count {V : Type} (C : Finset V) (t : ℕ) :
    (C.powerset.filter (fun K => K.card ≤ t)).card ≤ vol C.card t := by
  classical
  calc
    _ ≤ ((Finset.range (t+1)).biUnion (fun j => C.powersetCard j)).card := by
      apply Finset.card_le_card
      intro K hK
      obtain ⟨hsub, hsize⟩ := Finset.mem_filter.mp hK
      exact Finset.mem_biUnion.mpr ⟨K.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hsub, rfl⟩⟩
    _ ≤ ∑ j ∈ Finset.range (t+1), (C.powersetCard j).card := Finset.card_biUnion_le
    _ = _ := by simp [vol]

theorem slice_mass {A V : Type} (S : Finset A) (W : A → Finset V) (t : ℕ) :
    (∑ i ∈ S, ((W i).powerset.filter (fun J => J.card ≤ t)).card)^2 ≤
      S.card * (9^t * ∑ i ∈ S, 2^(W i).card) := by
  classical
  let f (i : A) := ((W i).powerset.filter (fun J => J.card ≤ t)).card
  have h (i : A) : f i ^ 2 ≤ 9^t * 2^(W i).card :=
    (Nat.pow_le_pow_left (low_count (W i) t) 2).trans (vol_sq _ _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℕ)) f
  calc
    _ ≤ S.card * ∑ i ∈ S, (f i)^2 := by simpa [f] using hc
    _ ≤ S.card * ∑ i ∈ S, (9^t * 2^(W i).card) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i _ => h i))
    _ = _ := congrArg (S.card * ·) (Finset.mul_sum ..).symm

theorem weighted_slices {A : Type} (F : Finset A) (w m p s : A → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hw : ∀ i ∈ F, 0 ≤ w i)
    (hm : ∀ i ∈ F, 0 ≤ m i) (hp : ∀ i ∈ F, 0 ≤ p i)
    (hs : ∀ i ∈ F, 0 ≤ s i)
    (h : ∀ i ∈ F, (m i)^2 ≤ b^2 * p i * s i) :
    (∑ i ∈ F, w i * m i)^2 ≤
      b^2 * (∑ i ∈ F, w i * p i) * (∑ i ∈ F, w i * s i) := by
  let a i := Real.sqrt (w i * p i)
  let c i := Real.sqrt (w i * s i)
  have ha i (hi : i ∈ F) : a i ^ 2 = w i * p i :=
    Real.sq_sqrt (mul_nonneg (hw i hi) (hp i hi))
  have hc i (hi : i ∈ F) : c i ^ 2 = w i * s i :=
    Real.sq_sqrt (mul_nonneg (hw i hi) (hs i hi))
  have hle : (∑ i ∈ F, w i * m i) ≤ b * ∑ i ∈ F, a i * c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg (w i))
    have hsq : (w i * m i)^2 ≤ (b * (a i * c i))^2 := by
      simp only [mul_pow, ha i hi, hc i hi]
      nlinarith only [hh]
    have hn : 0 ≤ b * (a i * c i) :=
      mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith only [hsq, hn, sq_nonneg (w i * m i - b * (a i * c i))]
  have hsum : 0 ≤ ∑ i ∈ F, w i * m i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hm i hi)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a c
  rw [Finset.sum_congr rfl ha, Finset.sum_congr rfl hc] at hcs
  calc
    _ ≤ (b * ∑ i ∈ F, a i * c i)^2 := pow_le_pow_left₀ hsum hle 2
    _ = b^2 * (∑ i ∈ F, a i * c i)^2 := mul_pow ..
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcs (sq_nonneg b)

end PrivateBook
```
