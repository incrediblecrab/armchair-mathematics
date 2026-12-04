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
  simp only [hx, if_false]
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
  conv_lhs => arg 2; ext b; rw [hat h, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  have term (b : I → Bool) :
      hat f b * (h z * chi b z) = (hat f b * chi b z) * h z := by ring
  simp_rw [term]
  rw [← Finset.sum_mul, inversion, mul_assoc]

theorem autocorr (f : (I → Bool) → ℝ) (a : I → Bool) :
    ∑ b, chi b a * (hat f b)^2 =
      Fintype.card (I → Bool) * ∑ z, f z * f (shift a z) := by
  classical
  have tr (b : I → Bool) : hat (fun z => f (shift a z)) b = chi b a * hat f b := by
    have e := Equiv.sum_comp (shiftEquiv a) (fun z => f (shift a z) * chi b z)
    change (∑ z, f (shift a (shift a z)) * chi b (shift a z)) =
      hat (fun z => f (shift a z)) b at e
    rw [← e, hat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have inv : shift a (shift a z) = z := (shiftEquiv a).left_inv z
    rw [inv, chi_shift_right]
    ring
  rw [← parseval]
  apply Finset.sum_congr rfl
  intro b _
  rw [tr]
  ring

end
end SyndromeCut



end Problem
