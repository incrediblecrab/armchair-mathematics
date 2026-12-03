import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- A partition into transversal triangles certifies that a color class is
-- maximum, even after adding arbitrary edges between different colors.
theorem thinning_triangle_partition_max {I F : Type*} [Fintype I] [Fintype F]
    [DecidableEq I] [DecidableEq F] (G : SimpleGraph (I × F)) (a : F)
    (htri : ∀ i c d, c ≠ d → G.Adj (i,c) (i,d))
    (hcol : ∀ i j, ¬ G.Adj (i,a) (j,a)) :
    G.indepNum = Fintype.card I := by
  classical
  apply le_antisymm
  · obtain ⟨U, hI, hcard⟩ := G.exists_isNIndepSet_indepNum
    rw [← hcard]
    have h := Finset.card_le_card_of_injOn (s := U) (t := Finset.univ)
      Prod.fst (fun _ _ => Finset.mem_univ _)
      (by
        rintro ⟨i,c⟩ hc ⟨j,d⟩ hd hij
        change i = j at hij
        subst j
        by_contra hne
        have hcd : c ≠ d := fun he => hne (Prod.ext rfl he)
        exact (G.isIndepSet_iff.mp hI) hc hd hne (htri i c d hcd))
    simpa using h
  · let f : I → I × F := fun i => (i,a)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    let S := Finset.univ.image f
    have hc : S.card = Fintype.card I := by
      exact (Finset.card_image_of_injective _ hf).trans Finset.card_univ
    rw [← hc]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    exact hcol i j

-- Local obstruction gadget. One triangle per label. Labels of the left
-- summand supply shared blockers; labels some j supply private blockers.
abbrev ThinLabel (k m : ℕ) := Fin k ⊕ Option (Fin m)

def thinHub (k m : ℕ) : ThinLabel k m × Fin 3 := (Sum.inr none, 1)
def thinLeaf {k m : ℕ} (j : Fin m) : ThinLabel k m × Fin 3 := (Sum.inr (some j), 2)
def thinCore {k m : ℕ} (i : Fin k) : ThinLabel k m × Fin 3 := (Sum.inl i, 0)

def thinExtra {k m : ℕ} (u v : ThinLabel k m × Fin 3) : Prop :=
  (u = thinHub k m ∧ ∃ j : Fin m, v = thinLeaf j) ∨
    ((u = thinHub k m ∨ ∃ j : Fin m, u = thinLeaf j) ∧ ∃ i : Fin k, v = thinCore i)

def thinGadget (k m : ℕ) : SimpleGraph (ThinLabel k m × Fin 3) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1 = v.1 ∨ thinExtra u v ∨ thinExtra v u)
  symm := by
    rintro u v ⟨hc, h | h | h⟩
    · exact ⟨hc.symm, Or.inl h.symm⟩
    · exact ⟨hc.symm, Or.inr (Or.inr h)⟩
    · exact ⟨hc.symm, Or.inr (Or.inl h)⟩
  loopless := by intro u h; exact h.1 rfl

theorem thinGadget_max (k m : ℕ) :
    (thinGadget k m).indepNum = Fintype.card (ThinLabel k m) :=
  thinning_triangle_partition_max _ (0 : Fin 3)
    (fun _ _ _ h => ⟨h, Or.inl rfl⟩) (fun _ _ h => h.1 rfl)

theorem thinGadget_leaf_adj {k m : ℕ} (j : Fin m) :
    (thinGadget k m).Adj (thinHub k m) (thinLeaf j) :=
  ⟨by decide, Or.inr (Or.inl (Or.inl ⟨rfl,j,rfl⟩))⟩

theorem thinGadget_hub_blocker {k m : ℕ} (x : ThinLabel k m) :
    (thinGadget k m).Adj (thinHub k m) (x,0) ↔
      x = Sum.inr none ∨ ∃ i : Fin k, x = Sum.inl i := by
  simp [thinGadget, thinExtra, thinHub, thinLeaf, thinCore, eq_comm]

theorem thinGadget_leaf_blocker {k m : ℕ} (j : Fin m) (x : ThinLabel k m) :
    (thinGadget k m).Adj (thinLeaf j) (x,0) ↔
      x = Sum.inr (some j) ∨ ∃ i : Fin k, x = Sum.inl i := by
  simp [thinGadget, thinExtra, thinHub, thinLeaf, thinCore, eq_comm]



end Problem
