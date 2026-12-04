import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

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



end Problem
