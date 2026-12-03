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

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

namespace MarkedMass

open Finset

private theorem sum_fibers {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (a : Finset κ) (f : ι → κ) (hf : ∀ x ∈ u, f x ∈ a) :
    ∑ j ∈ a, (u.filter fun x => f x = j).card = u.card := by
  classical
  calc
    _ = ∑ j ∈ a, ∑ x ∈ u, if f x = j then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_filter]
      simp
    _ = ∑ x ∈ u, ∑ j ∈ a, if f x = j then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ x ∈ u, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hf x hx]
    _ = _ := by simp

def cell {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ)
    (j : κ) : Finset ι := u.filter fun x => f x = j

def rich {ι κ : Type*} [DecidableEq κ] (u : Finset ι) (f : ι → κ)
    (cost : ι → ℕ) (m t : ℕ) (j : κ) : Prop :=
  m < (cell u f j).card ∧
    2 * ((cell u f j).filter fun x => t < cost x).card ≤ (cell u f j).card

open Classical in
theorem marked_mass {ι κ : Type*} [DecidableEq κ]
    (u : Finset ι) (a : Finset κ) (f : ι → κ) (cost : ι → ℕ)
    (hf : ∀ x ∈ u, f x ∈ a) (m t : ℕ) :
    u.card ≤ (u.filter fun x => rich u f cost m t (f x)).card +
      m * a.card + 2 * (u.filter fun x => t < cost x).card := by
  classical
  let g := u.filter fun x => rich u f cost m t (f x)
  let b := u.filter fun x => t < cost x
  have hg : ∀ x ∈ g, f x ∈ a := fun x hx => hf x (Finset.mem_filter.mp hx).1
  have hb : ∀ x ∈ b, f x ∈ a := fun x hx => hf x (Finset.mem_filter.mp hx).1
  have hp (j : κ) : (cell u f j).card ≤
      (cell g f j).card + m + 2 * (cell b f j).card := by
    have hbad : cell b f j = (cell u f j).filter fun x => t < cost x := by
      ext x
      simp only [cell, b, Finset.mem_filter]
      tauto
    by_cases h : rich u f cost m t j
    · have heq : cell g f j = cell u f j := by
        ext x
        simp only [cell, g, Finset.mem_filter]
        exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
          fun hx => ⟨⟨hx.1, hx.2.symm ▸ h⟩, hx.2⟩⟩
      rw [heq]
      omega
    · rw [hbad]
      unfold rich at h
      omega
  change u.card ≤ g.card + m * a.card + 2 * b.card
  calc
    u.card = ∑ j ∈ a, (cell u f j).card := (sum_fibers u a f hf).symm
    _ ≤ ∑ j ∈ a, ((cell g f j).card + m + 2 * (cell b f j).card) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cell,
        sum_fibers g a f hg, sum_fibers b a f hb]
      simp [Nat.mul_comm]

end MarkedMass



end Problem
