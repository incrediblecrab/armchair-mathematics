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

theorem thinning_power_parameters (k : ℕ) (hk : 1 ≤ k)
    (D ε h m : ℝ) (hD : 1 ≤ D) (hε : ε ≤ k) (hh : 0 ≤ h)
    (hm : m ≤ h * D ^ ((k : ℝ) - ε)) :
    let p : ℝ := D ^ (ε / k) / (4 * D)
    0 < p ∧ p ≤ 1 ∧ p^(k+1) * m ≤ p * h / 4 ∧
      Real.log (4 * p * D) = (ε / k) * Real.log D := by
  dsimp only
  let x : ℝ := D ^ (ε / k)
  let p : ℝ := x / (4 * D)
  change 0 < p ∧ p ≤ 1 ∧ p^(k+1) * m ≤ p * h / 4 ∧
    Real.log (4*p*D) = (ε / k) * Real.log D
  have hd : 0 < D := by linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx : 0 < x := Real.rpow_pos_of_pos hd _
  have hp : 0 < p := div_pos hx (by positivity)
  have hxd : x ≤ D := calc
    x ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD
      ((div_le_iff₀ hk').mpr (by simpa using hε))
    _ = D := Real.rpow_one _
  have hxk : x^k = D^ε := by
    change (D ^ (ε / k)) ^ k = D ^ ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, div_mul_cancel₀ _ hk'.ne']
  have hprod : x^k * D^((k : ℝ) - ε) = D^k := by
    rw [hxk, ← Real.rpow_add hd, add_sub_cancel, Real.rpow_natCast]
  have hnorm : p^k * D^((k : ℝ) - ε) = 1 / (4 : ℝ)^k := by
    dsimp [p]
    rw [div_pow, mul_pow]
    field_simp [hd.ne']
    nlinarith only [hprod]
  have hfour : (4 : ℝ) ≤ 4^k := by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hk)
  have hfrac : 1 / (4 : ℝ)^k ≤ 1/4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hscale : 4*p*D = x := by dsimp [p]; field_simp
  refine ⟨hp, (div_le_iff₀ (show 0 < 4*D by positivity)).mpr (by linarith), ?_, ?_⟩
  · calc
      p^(k+1) * m ≤ p^(k+1) * (h * D^((k : ℝ) - ε)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = p*h*(p^k * D^((k : ℝ) - ε)) := by rw [pow_succ]; ring
      _ ≤ p*h*(1/4) := mul_le_mul_of_nonneg_left (hnorm.le.trans hfrac)
        (mul_nonneg hp.le hh)
      _ = _ := by ring
  · rw [hscale]
    exact Real.log_rpow hd _

theorem thinning_cliqueFree_induce {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W U : Finset V) (t : ℕ)
    (hUW : U ⊆ W) (hfree : ∀ C ∈ (G.cliqueFinset t).filter (· ⊆ W), ¬ C ⊆ U) :
    (G.induce (U : Set V)).CliqueFree t := by
  classical
  intro C hC
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hCU : C.map e ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  have hcl : G.IsNClique t (C.map e) := by
    apply SimpleGraph.isNClique_iff.mpr
    refine ⟨?_, by simpa using (SimpleGraph.isNClique_iff.mp hC).2⟩
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact (SimpleGraph.isNClique_iff.mp hC).1 ha hb (fun he => hne (congrArg e he))
  exact hfree _ (Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_cliqueFinset_iff.mpr hcl, fun _ hx => hUW (hCU hx)⟩) hCU

theorem thinning_degree_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : ↥U) :
    (G.induce (U : Set V)).degree v = (U.filter (G.Adj v.val)).card := by
  classical
  let H := G.induce (U : Set V)
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (H.neighborFinset v).map e = U.filter (G.Adj v.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨a.property, (SimpleGraph.mem_neighborFinset _ _ _).mp ha⟩
    · intro hx
      obtain ⟨hxU, hAdj⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hxU⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hAdj, rfl⟩
  have hc := congrArg Finset.card he
  simpa only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] using hc

#find _ ≤ SimpleGraph.indepNum _
#find SimpleGraph.indepNum _ ≤ SimpleGraph.indepNum _



end Problem
