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

theorem thinning_delete_ratio {n s D L E d x : ℝ}
    (hn : 0 < n) (hs : 1 ≤ s) (hD : 4 ≤ D)
    (hL : 0 < L) (hroom : 4*L ≤ n) (hE : 0 ≤ E)
    (hdeg : d*(n-L) = n*D - 2*D*L + 2*E)
    (hdrop : 2*E < D*L) (hx : x ≤ s-1)
    (hcost : 4*s*E/(n*D) + 2*s*L/(n*Real.log D) < 1) :
    2 ≤ d ∧ d < D ∧ x*d/((n-L)*Real.log d) < s*D/(n*Real.log D) := by
  have hN : 0 < n-L := by linarith
  have hdpos : 0 < D := by linarith
  have hlog := Real.log_pos (show 1 < D by linarith)
  have hlo : D/2 ≤ d := by
    apply le_of_mul_le_mul_right (a := n-L)
    · nlinarith only [hdeg, hE, mul_nonneg hdpos.le (show 0 ≤ n-3*L by linarith)]
    · exact hN
  have hhi : d < D := by
    apply lt_of_mul_lt_mul_right (a := n-L)
    · linarith only [hdeg, hdrop]
    · exact hN.le
  have hd : 0 < d := by linarith
  have hdlog := Real.log_pos (show 1 < d by linarith)
  have hr : D/d - 1 ≤ 2*L/n := by
    have hr' : (D-d)*n ≤ (2*L)*d := by
      have h₁ : (D-d)*(n-L) ≤ D*L := by linarith only [hdeg, hE]
      have h₂ := mul_le_mul_of_nonneg_right h₁ hn.le
      have h₃ : D*L*n ≤ 2*L*d*(n-L) := by
        nlinarith only [mul_nonneg hL.le (show 0 ≤ D*(n-4*L) by positivity),
          mul_nonneg hL.le hE, congrArg (fun z : ℝ => 2*L*z) hdeg]
      exact le_of_mul_le_mul_right (by linarith only [h₂,h₃] :
        ((D-d)*n)*(n-L) ≤ (2*L*d)*(n-L)) hN
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    field_simp [hn.ne']
    linarith only [hr']
  have hlogloss : Real.log D - Real.log d ≤ 2*L/n := by
    rw [← Real.log_div hdpos.ne' hd.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hdpos hd)).trans hr
  have hsq : n^2 ≤ 2*(n-L)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n-4*L by linarith) hn.le, sq_nonneg L]
  have hbound : n^2*d ≤ (n-L)*(n*D+4*E) := by
    apply le_of_mul_le_mul_right (a := n-L) _ hN
    have h₁ := mul_le_mul_of_nonneg_right hsq hE
    have h₂ : n^2*d*(n-L) = n^2*(n*D-2*D*L+2*E) := by rw [mul_assoc, hdeg]
    nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hn.le hdpos.le) (sq_nonneg L)]
  have hfrac : n*d/(D*(n-L)) ≤ 1 + 4*E/(n*D) := by
    calc
      _ = n^2*d/(n*D*(n-L)) := by field_simp <;> ring
      _ ≤ ((n-L)*(n*D+4*E))/(n*D*(n-L)) :=
        div_le_div_of_nonneg_right hbound (by positivity)
      _ = _ := by field_simp <;> ring
  have htlog : 1 - Real.log d/Real.log D ≤ 2*L/(n*Real.log D) := by
    calc
      _ = (Real.log D - Real.log d)/Real.log D := by rw [sub_div, div_self hlog.ne']
      _ ≤ (2*L/n)/Real.log D := div_le_div_of_nonneg_right hlogloss hlog.le
      _ = _ := by rw [div_div]
  have hcost' : s*(4*E/(n*D)) + s*(2*L/(n*Real.log D)) < 1 := by
    convert hcost using 1 <;> ring
  have h₁ := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ s-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hx (show 0 ≤ n*d/(D*(n-L)) by positivity)
  have h₃ : x*(n*d/(D*(n-L))) < s*(Real.log d/Real.log D) := by
    have ht := mul_le_mul_of_nonneg_left htlog (show 0 ≤ s by linarith)
    linarith only [h₁,h₂,hcost',ht,(show 0 ≤ 4*E/(n*D) by positivity)]
  refine ⟨by linarith, hhi, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hN hdlog) (mul_pos hn hlog)]
  field_simp [hdpos.ne', hN.ne', hlog.ne'] at h₃
  linarith only [h₃]

-- When L=N[w] in a regular graph, E=D+D*h/2, where h is the
-- average, over u adjacent to w, of |N(u) ∩ N(w)|. A failed
-- deletion budget then forces a large *independent* common neighborhood.
theorem thinning_failed_deletion_codegree {n D s L E h : ℝ}
    (hn : 0 < n) (hD : 0 < D) (hs : 0 < s) (hsparse : 16*s ≤ n)
    (hlocal : E = D + D*h/2)
    (hlogcost : 2*s*L/(n*Real.log D) ≤ 1/2)
    (hfail : 1 ≤ 4*s*E/(n*D) + 2*s*L/(n*Real.log D)) :
    n/(8*s) ≤ h := by
  have hhalf : 1/2 ≤ 4*s*E/(n*D) := by linarith
  have hc := (le_div_iff₀ (mul_pos hn hD)).mp hhalf
  rw [hlocal] at hc
  have hmult : D*(n/2) ≤ D*(4*s + 2*s*h) := by linarith only [hc]
  have hcancel := le_of_mul_le_mul_left hmult hD
  rw [div_le_iff₀ (show 0 < 8*s by positivity)]
  linarith only [hcancel,hsparse]



end Problem
