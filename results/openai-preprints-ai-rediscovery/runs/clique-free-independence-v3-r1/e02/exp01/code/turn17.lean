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

open scoped Classical

-- Two rows of k labels, with three colors at each label. Across colors,
-- vertices are adjacent exactly when their labels share a row or column.
abbrev ThinRookLabel (k : ℕ) := Bool × Fin k

def thinRook (k : ℕ) : SimpleGraph (ThinRookLabel k × Fin 3) where
  Adj u v := u.2 ≠ v.2 ∧ (u.1.1 = v.1.1 ∨ u.1.2 = v.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem thinRook_free (k : ℕ) : (thinRook k).CliqueFree 4 := by
  intro T h
  obtain ⟨hcl,hc⟩ := h
  have hh := Finset.card_le_card_of_injOn (s := T)
    (t := (Finset.univ : Finset (Fin 3))) Prod.snd
    (fun _ _ => Finset.mem_univ _)
    (by
      intro u hu v hv he
      by_contra hne
      exact (hcl hu hv hne).1 he)
  simpa [hc] using hh

theorem thinRook_max (k : ℕ) :
    (thinRook k).indepNum = Fintype.card (ThinRookLabel k) := by
  classical
  apply le_antisymm
  · obtain ⟨U, hI, hc⟩ := (thinRook k).exists_isNIndepSet_indepNum
    rw [← hc]
    have h := Finset.card_le_card_of_injOn (s := U) (t := Finset.univ)
      Prod.fst (fun _ _ => Finset.mem_univ _)
      (by
        rintro ⟨i,c⟩ hc ⟨j,d⟩ hd hij
        change i = j at hij
        subst j
        by_contra hne
        have hcd : c ≠ d := fun he => hne (Prod.ext rfl he)
        exact ((thinRook k).isIndepSet_iff.mp hI) hc hd hne ⟨hcd, Or.inl rfl⟩)
    simpa using h
  · let f : ThinRookLabel k → ThinRookLabel k × Fin 3 := fun i => (i,0)
    have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    let S := Finset.univ.image f
    have hc : S.card = Fintype.card (ThinRookLabel k) :=
      (Finset.card_image_of_injective _ hf).trans Finset.card_univ
    rw [← hc]
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ S from hx)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    exact he.1 rfl

-- For a nonzero color these are precisely the labels of its blockers.
def thinRookBlock {k : ℕ} (a : ThinRookLabel k) : Finset (ThinRookLabel k) :=
  insert (!a.1, a.2) ({a.1} ×ˢ Finset.univ)

theorem thinRookBlock_mem {k : ℕ} (a b : ThinRookLabel k) :
    b ∈ thinRookBlock a ↔ a.1 = b.1 ∨ a.2 = b.2 := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  cases i <;> cases j <;> simp [thinRookBlock, eq_comm]

theorem thinRookBlock_card {k : ℕ} (a : ThinRookLabel k) :
    (thinRookBlock a).card = k+1 := by
  obtain ⟨i,x⟩ := a
  cases i <;> simp [thinRookBlock, Finset.card_product]

theorem thinRook_regular (k : ℕ) :
    (thinRook k).IsRegularOfDegree (2*(k+1)) := by
  classical
  intro v
  have hn : (thinRook k).neighborFinset v =
      (thinRookBlock v.1) ×ˢ (Finset.univ.erase v.2) := by
    ext w
    rw [SimpleGraph.neighborFinset_eq_filter]
    simp [thinRook, thinRookBlock_mem, and_comm, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_product,
    thinRookBlock_card]
  simp [Finset.card_erase_of_mem, Nat.mul_comm]

-- The endpoints of a same-row, different-column edge share an entire
-- row of k blockers but each also has a private blocker.
theorem thinRook_overlap {k : ℕ} (r : Bool) (x y : Fin k) (h : x ≠ y) :
    thinRookBlock (r,x) ∩ thinRookBlock (r,y) = {r} ×ˢ Finset.univ := by
  ext a
  simp only [Finset.mem_inter, thinRookBlock_mem, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_univ, and_true]
  grind

theorem thinRook_private {k : ℕ} (r : Bool) (x y : Fin k) (h : x ≠ y) :
    (!r,x) ∈ thinRookBlock (r,x) \ thinRookBlock (r,y) := by
  cases r <;> simp [thinRookBlock_mem, h.symm]



end Problem
