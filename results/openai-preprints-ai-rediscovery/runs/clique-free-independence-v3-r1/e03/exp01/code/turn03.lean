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

theorem thinning_weighted_sample {V : Type*} [DecidableEq V]
    (W : Finset V) (E F : Finset (Finset V)) (t : ℕ) (p b : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hE : ∀ X ∈ E, X ⊆ W ∧ X.card = 2)
    (hF : ∀ X ∈ F, X ⊆ W ∧ X.card = t)
    (select : ∀ (I : Finset (V ⊕ (Finset V ⊕ Finset V)))
      (T : (V ⊕ (Finset V ⊕ Finset V)) → Finset V)
      (a : (V ⊕ (Finset V ⊕ Finset V)) → ℝ),
      (∀ i ∈ I, T i ⊆ W) →
      ∃ S ⊆ W, (∑ i ∈ I, a i * p ^ (T i).card) ≤
        ∑ i ∈ I, if T i ⊆ S then a i else 0) :
    ∃ S ⊆ W,
      p * W.card - b * p^2 * E.card - p^t * F.card ≤
        (S.card : ℝ) - b * (E.filter (· ⊆ S)).card - (F.filter (· ⊆ S)).card := by
  classical
  let T : (V ⊕ (Finset V ⊕ Finset V)) → Finset V :=
    Sum.elim (fun v => {v}) (Sum.elim id id)
  let a : (V ⊕ (Finset V ⊕ Finset V)) → ℝ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -b) (fun _ => -1))
  obtain ⟨S, hSW, h⟩ := select (W.disjSum (E.disjSum F)) T a (by
    intro i hi
    rcases i with v | (X | X)
    · exact Finset.singleton_subset_iff.mpr (by simpa using hi)
    · exact (hE X (by simpa using hi)).1
    · exact (hF X (by simpa using hi)).1)
  have hom (B : Finset (Finset V)) (k : ℕ) (w : ℝ)
      (hc : ∀ X ∈ B, X.card = k) :
      (∑ X ∈ B, w * p ^ X.card) = (B.card : ℝ) * (w * p^k) := by
    calc
      _ = ∑ _X ∈ B, w * p^k :=
        Finset.sum_congr rfl fun X hX => by rw [hc X hX]
      _ = _ := by simp [nsmul_eq_mul]
  have cnt {ι : Type*} (B : Finset ι) (q : ι → Prop) [DecidablePred q] (w : ℝ) :
      (∑ x ∈ B, if q x then w else 0) = ((B.filter q).card : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hv : W.filter (fun v => ({v} : Finset V) ⊆ S) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    exact ⟨And.right, fun hv => ⟨hSW hv, hv⟩⟩
  simp only [Finset.sum_disjSum] at h
  change
    (∑ v ∈ W, (1 : ℝ) * p ^ ({v} : Finset V).card) +
        ((∑ X ∈ E, (-b) * p ^ X.card) + ∑ X ∈ F, (-1 : ℝ) * p ^ X.card) ≤
      (∑ v ∈ W, if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0) +
        ((∑ X ∈ E, if X ⊆ S then -b else 0) +
          ∑ X ∈ F, if X ⊆ S then (-1 : ℝ) else 0) at h
  rw [hom E 2 (-b) (fun X hX => (hE X hX).2),
    hom F t (-1) (fun X hX => (hF X hX).2),
    cnt W _ 1, hv, cnt E _ (-b), cnt F _ (-1)] at h
  simp only [Finset.card_singleton, pow_one, one_mul, Finset.sum_const,
    nsmul_eq_mul] at h
  exact ⟨S, hSW, by linarith only [h]⟩

#check SimpleGraph.cliqueFinset_two
#check SimpleGraph.card_cliqueFinset_two
#check SimpleGraph.card_edgeFinset
#check SimpleGraph.CliqueFree
#check SimpleGraph.IsNClique.map
#check SimpleGraph.Embedding.induce
#check SimpleGraph.Embedding.map_isNClique
#check SimpleGraph.sum_degrees_eq_twice_card_edges
#check SimpleGraph.induceHom
#check SimpleGraph.induceSym2
#check SimpleGraph.edgeFinset_mono



end Problem
