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

theorem thinning_exchange {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S R U : Finset V) (hS : G.IsIndepSet (S : Set V))
    (hmax : S.card = G.indepNum) (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hU : G.IsIndepSet (U : Set V))
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R) :
    U.card ≤ R.card := by
  classical
  have hnew : G.IsIndepSet (↑((S \ R) ∪ U) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    change x ∈ (S \ R) ∪ U at hx
    change y ∈ (S \ R) ∪ U at hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact (G.isIndepSet_iff.mp hS) (Finset.mem_sdiff.mp hx).1
        (Finset.mem_sdiff.mp hy).1 hxy
    · exact fun he => (Finset.mem_sdiff.mp hx).2
        (hcover y hy x (Finset.mem_sdiff.mp hx).1 he.symm)
    · exact fun he => (Finset.mem_sdiff.mp hy).2
        (hcover x hx y (Finset.mem_sdiff.mp hy).1 he)
    · exact (G.isIndepSet_iff.mp hU) hx hy hxy
  have hc := hnew.card_le_indepNum
  rw [← hmax, Finset.card_union_of_disjoint (hdis.symm.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset hRS] at hc
  have := Finset.card_le_card hRS
  omega

-- Choose an independent mask F(s) inside each block N(s), for example
-- N(s) ∩ N(w_s) with w_s adjacent to s. Accept u only if it passes
-- every incident mask. Only edges with disjoint blockers need repair;
-- E lists these surviving edges in one orientation each.
theorem thinning_masked_repair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S R U : Finset V) (F : V → Set V) (E : Finset (V × V))
    (hS : G.IsIndepSet (S : Set V)) (hmax : S.card = G.indepNum)
    (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R)
    (hlocal : ∀ s ∈ R, G.IsIndepSet (F s))
    (hpass : ∀ u ∈ U, ∀ s ∈ R, G.Adj u s → u ∈ F s)
    (hedge : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
      (∀ s ∈ S, ¬ (G.Adj u s ∧ G.Adj v s)) → (u,v) ∈ E ∨ (v,u) ∈ E) :
    U.card ≤ R.card + E.card := by
  classical
  let A := E.image Prod.fst
  let L := U \ A
  have hLU : L ⊆ U := Finset.sdiff_subset
  have hI : G.IsIndepSet (L : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv he
    have hu' := hLU hu
    have hv' := hLU hv
    have hm (s : V) (hs : s ∈ S) : ¬ (G.Adj u s ∧ G.Adj v s) := by
      rintro ⟨hus, hvs⟩
      have hr := hcover u hu' s hs hus
      exact (G.isIndepSet_iff.mp (hlocal s hr))
        (hpass u hu' s hr hus) (hpass v hv' s hr hvs) huv he
    rcases hedge u hu' v hv' he hm with h | h
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image_of_mem Prod.fst h)
    · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem Prod.fst h)
  have hc := thinning_exchange G S R L hS hmax hRS (hdis.mono_left hLU) hI
    (fun u hu => hcover u (hLU hu))
  have hsub : U ⊆ L ∪ A := by
    intro u hu
    by_cases h : u ∈ A
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,h⟩)
  have ha : A.card ≤ E.card := Finset.card_image_le
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hc ha))

-- Two-blocker regime: m outside vertices, |S| = 2m/D. If at least
-- 3m/4 vertices can be given equal acceptance probability 4/D, and
-- uncovered-edge endpoints pass independently, mD/32 uncovered edges
-- cannot prevent an exchange.
theorem thinning_two_blocker_repair_budget {m D g e : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hg : 3*m/4 ≤ g) (he : e ≤ m*D/32) :
    2*m/D + e*(4/D)^2 < g*(4/D) := by
  have h₁ := mul_le_mul_of_nonneg_right hg hD.le
  have h₂ := mul_pos hm hD
  field_simp [ne_of_gt hD]
  nlinarith only [h₁, he, h₂]



end Problem
