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

namespace MarkedLaw

open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def states (G : SimpleGraph V) : Finset (Finset V) :=
  univ.filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

open Classical in
noncomputable def off (G : SimpleGraph V) (v : V) (s : Finset V) : Finset V :=
  s.filter fun x => x ≠ v ∧ ¬ G.Adj v x

open Classical in
noncomputable def load (G : SimpleGraph V) (v : V) (s : Finset V) : ℕ :=
  (s.filter fun x => G.Adj v x).card

theorem mem_states (G : SimpleGraph V) (s : Finset V) :
    s ∈ states G ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by
  classical
  simp [states]

omit [Fintype V] in
theorem mem_off (G : SimpleGraph V) (v x : V) (s : Finset V) :
    x ∈ off G v s ↔ x ∈ s ∧ x ≠ v ∧ ¬ G.Adj v x := by
  classical
  simp [off]

theorem projection_count (G : SimpleGraph V) (v : V) :
    ((states G).image (off G v)).card =
      ((states G).filter fun s => v ∈ s).card := by
  classical
  have hoff {a : Finset V} (ha : a ∈ (states G).image (off G v)) : v ∉ a := by
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    intro hv
    exact ((mem_off G v v s).mp hv).2.1 rfl
  apply Finset.card_bij (fun a _ => insert v a)
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨(mem_states G _).mpr ?_, by simp⟩
    intro x hx y hy
    rcases mem_insert.mp hx with ex | hx <;>
      rcases mem_insert.mp hy with ey | hy
    · simp [ex, ey]
    · rw [ex]
      exact ((mem_off G v y s).mp hy).2.2
    · rw [ey]
      exact fun h => ((mem_off G v x s).mp hx).2.2 h.symm
    · exact (mem_states G s).mp hs x ((mem_off G v x s).mp hx).1
        y ((mem_off G v y s).mp hy).1
  · intro a ha b hb heq
    have h := congrArg (fun s : Finset V => s.erase v) heq
    simpa [hoff ha, hoff hb] using h
  · intro s hs
    obtain ⟨hs, hv⟩ := mem_filter.mp hs
    refine ⟨off G v s, mem_image.mpr ⟨s, hs, rfl⟩, ?_⟩
    ext x
    rw [mem_insert, mem_off]
    constructor
    · rintro (rfl | h)
      · exact hv
      · exact h.1
    · intro hx
      by_cases he : x = v
      · exact Or.inl he
      · exact Or.inr ⟨hx, he, (mem_states G s).mp hs v hv x hx⟩

theorem projection_volume (G : SimpleGraph V) :
    ∑ v : V, ((states G).image (off G v)).card =
      ∑ s ∈ states G, s.card := by
  classical
  simp_rw [projection_count]
  calc
    _ = ∑ v : V, ∑ s ∈ states G, if v ∈ s then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ s ∈ states G, ∑ v : V, if v ∈ s then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp

open Classical in
theorem total_load (G : SimpleGraph V) (s : Finset V) :
    ∑ v : V, load G v s = ∑ x ∈ s, (univ.filter fun v => G.Adj v x).card := by
  classical
  calc
    _ = ∑ v : V, ∑ x ∈ s, if G.Adj v x then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp [load]
    _ = ∑ x ∈ s, ∑ v : V, if G.Adj v x then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp

open Classical in
theorem load_tail_volume (G : SimpleGraph V) (D t : ℕ)
    (hD : ∀ x : V, (univ.filter fun v => G.Adj v x).card ≤ D) :
    (t+1) * (∑ v : V, ((states G).filter fun s => t < load G v s).card) ≤
      D * ∑ s ∈ states G, s.card := by
  classical
  have ht (v : V) :
      (t+1) * ((states G).filter fun s => t < load G v s).card ≤
        ∑ s ∈ states G, load G v s := by
    let b := (states G).filter fun s => t < load G v s
    calc
      _ = ∑ _s ∈ b, (t+1) := by simp [b, Nat.mul_comm]
      _ ≤ ∑ s ∈ b, load G v s := Finset.sum_le_sum fun s hs =>
        Nat.succ_le_of_lt (mem_filter.mp hs).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ v : V, ∑ s ∈ states G, load G v s := sum_le_sum fun v _ => ht v
    _ = ∑ s ∈ states G, ∑ v : V, load G v s := Finset.sum_comm
    _ ≤ ∑ s ∈ states G, D * s.card := by
      apply sum_le_sum
      intro s _
      rw [total_load]
      calc
        _ ≤ ∑ _x ∈ s, D := sum_le_sum fun x _ => hD x
        _ = _ := by simp [Nat.mul_comm]
    _ = _ := (Finset.mul_sum ..).symm

end MarkedLaw



end Problem
