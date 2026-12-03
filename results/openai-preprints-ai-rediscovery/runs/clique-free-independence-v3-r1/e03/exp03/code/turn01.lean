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

namespace MarkedLink

variable {V : Type} [DecidableEq V]

def Free (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

private theorem free_union (G : SimpleGraph V) (a s : Finset V) :
    Free G (a ∪ s) ↔
      Free G a ∧ Free G s ∧ ∀ x ∈ s, ∀ y ∈ a, ¬ G.Adj x y := by
  simp only [Free, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (Or.inl hx) y (Or.inl hy),
      fun x hx y hy => h x (Or.inr hx) y (Or.inr hy),
      fun x hx y hy => h x (Or.inr hx) y (Or.inl hy)⟩
  · rintro ⟨ha, hs, hc⟩ x (hx | hx) y (hy | hy)
    · exact ha x hx y hy
    · exact fun h => hc y hy x hx h.symm
    · exact hc x hx y hy
    · exact hs x hx y hy

open Classical in
theorem local_lower_tail_count (G : SimpleGraph V) (v : V)
    (N a : Finset V) (t : ℕ)
    (hN : ∀ x ∈ N, G.Adj v x)
    (ha : Free G a) (hout : ∀ x ∈ a, ¬ G.Adj v x) :
    (((insert v N).powerset.filter fun s =>
      Free G (a ∪ s) ∧ (s.erase v).card ≤ t).card =
    1 + (((N.filter fun x => ∀ y ∈ a, ¬ G.Adj x y).powerset.filter
      fun j => Free G j ∧ j.card ≤ t).card := by
  classical
  let H := N.filter fun x => ∀ y ∈ a, ¬ G.Adj x y
  let F := H.powerset.filter fun j => Free G j ∧ j.card ≤ t
  have hsub : ∀ {s}, s ∈ F → s ⊆ H := by
    intro s hs
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hvH : v ∉ H := by
    intro h
    exact G.loopless v (hN v (Finset.mem_filter.mp h).1)
  have hsingle : ({v} : Finset V) ∉ F := by
    intro h
    exact hvH (hsub h (by simp))
  have heq : ((insert v N).powerset.filter fun s =>
      Free G (a ∪ s) ∧ (s.erase v).card ≤ t) = insert {v} F := by
    ext s
    constructor
    · intro h
      obtain ⟨hpow, hfree, ht⟩ := Finset.mem_filter.mp h
      have hs := Finset.mem_powerset.mp hpow
      obtain ⟨_, hsi, hcross⟩ := (free_union G a s).mp hfree
      by_cases hv : v ∈ s
      · apply Finset.mem_insert.mpr
        left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hs hx) with he | hn
          · exact he
          · exact (hsi v hv x hx (hN x hn)).elim
        · rintro rfl
          exact hv
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hsi, ?_⟩
        · intro x hx
          apply Finset.mem_filter.mpr
          refine ⟨?_, hcross x hx⟩
          rcases Finset.mem_insert.mp (hs hx) with he | hn
          · exact (hv (he ▸ hx)).elim
          · exact hn
        · simpa [hv] using ht
    · intro h
      rcases Finset.mem_insert.mp h with he | hF
      · subst s
        apply Finset.mem_filter.mpr
        refine ⟨by simp, (free_union G a {v}).mpr ⟨ha, ?_, ?_⟩, by simp⟩
        · simp [Free]
        · simpa using hout
      · obtain ⟨_, hfree, ht⟩ := Finset.mem_filter.mp hF
        have hs := hsub hF
        have hv : v ∉ s := fun h => hvH (hs h)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_,
          (free_union G a s).mpr ⟨ha, hfree, ?_⟩, ?_⟩
        · intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (hs hx)).1
        · intro x hx
          exact (Finset.mem_filter.mp (hs hx)).2
        · simpa [hv] using ht
  change _ = 1 + F.card
  rw [heq]
  simp [hsingle, Nat.add_comm]

end MarkedLink



end Problem
