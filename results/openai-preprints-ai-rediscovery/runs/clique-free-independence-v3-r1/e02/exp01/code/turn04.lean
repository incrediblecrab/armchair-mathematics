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

theorem thinning_common_indep {V : Type*} (G : SimpleGraph V)
    (hfree : G.CliqueFree 4) {a b : V} (hab : G.Adj a b) :
    G.IsIndepSet (G.commonNeighbors a b) := by
  classical
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv huv he
  have hau : G.Adj a u := hu.1
  have hbu : G.Adj b u := hu.2
  have hav : G.Adj a v := hv.1
  have hbv : G.Adj b v := hv.2
  have h₂ : G.IsClique ({u, v} : Set V) :=
    SimpleGraph.isClique_pair.mpr (fun _ => he)
  have h₃ := h₂.insert (a := b) (by
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hbu
    · exact hbv)
  have h₄ := h₃.insert (a := a) (by
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hab
    · exact hau
    · exact hav)
  apply hfree {a, b, u, v}
  refine ⟨?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using h₄
  · have ha : a ∉ ({b, u, v} : Finset V) := by simp [hab.ne, hau.ne, hav.ne]
    have hb : b ∉ ({u, v} : Finset V) := by simp [hbu.ne, hbv.ne]
    simp [ha, hb, huv]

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

-- For R = B_v and U the neighbors u with B_u ⊆ B_v, this bounds
-- the total overlap incidence of all edges with no new blocker.
theorem thinning_covered_incidence {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : G.CliqueFree 4)
    (S R U : Finset V) (v : V) (hS : G.IsIndepSet (S : Set V))
    (hmax : S.card = G.indepNum) (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hvR : ∀ s ∈ R, G.Adj v s) (hvU : ∀ u ∈ U, G.Adj v u)
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R) :
    (∑ s ∈ R, (U.filter (G.Adj s)).card) ≤ R.card ^ 2 := by
  classical
  calc
    _ ≤ ∑ _s ∈ R, R.card := by
      apply Finset.sum_le_sum
      intro s hs
      let F := U.filter (G.Adj s)
      have hFU : F ⊆ U := Finset.filter_subset _ _
      have hcommon : ∀ u ∈ F, u ∈ G.commonNeighbors v s := by
        intro u hu
        exact ⟨hvU u (hFU hu), (Finset.mem_filter.mp hu).2⟩
      have hI := G.isIndepSet_iff.mp (thinning_common_indep G hfree (hvR s hs))
      apply thinning_exchange G S R F hS hmax hRS (hdis.mono_left hFU)
      · exact G.isIndepSet_iff.mpr (fun x hx y hy hxy =>
          hI (hcommon x hx) (hcommon y hy) hxy)
      · exact fun u hu => hcover u (hFU hu)
    _ = _ := by simp [pow_two]



end Problem
