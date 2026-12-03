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

theorem thinning_graph_sample {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (F : Finset (Finset V)) (t : ℕ) (p b : ℝ)
    (hF : ∀ X ∈ F, X ⊆ W ∧ X.card = t)
    (select : ∀ (I : Finset (V ⊕ ((V × V) ⊕ Finset V)))
      (T : (V ⊕ ((V × V) ⊕ Finset V)) → Finset V)
      (a : (V ⊕ ((V × V) ⊕ Finset V)) → ℝ),
      (∀ i ∈ I, T i ⊆ W) →
      ∃ S ⊆ W, (∑ i ∈ I, a i * p ^ (T i).card) ≤
        ∑ i ∈ I, if T i ⊆ S then a i else 0) :
    ∃ S ⊆ W,
      p * W.card - b * p^2 * (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) -
        p^t * F.card ≤
      (S.card : ℝ) - b * (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) -
        (F.filter (· ⊆ S)).card := by
  classical
  let edges (R : Finset V) := (R.product R).filter fun e => G.Adj e.1 e.2
  have hedge (R : Finset V) :
      ((edges R).card : ℝ) = ∑ v ∈ R, ((R.filter (G.Adj v)).card : ℝ) := by
    exact_mod_cast (show (edges R).card = ∑ v ∈ R, (R.filter (G.Adj v)).card by
      simp only [edges, Finset.card_filter]
      first
      | exact Finset.sum_product R R (fun x y => if G.Adj x y then 1 else 0)
      | exact Finset.sum_product R R (fun e => if G.Adj e.1 e.2 then 1 else 0)
      | exact Finset.sum_product' R R (fun x y => if G.Adj x y then 1 else 0)
      | exact Finset.sum_product' R R (fun e => if G.Adj e.1 e.2 then 1 else 0)
      | apply Finset.sum_product
      | apply Finset.sum_product')
  let T : (V ⊕ ((V × V) ⊕ Finset V)) → Finset V :=
    Sum.elim (fun v => {v}) (Sum.elim (fun e => {e.1, e.2}) id)
  let a : (V ⊕ ((V × V) ⊕ Finset V)) → ℝ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -b) (fun _ => -1))
  have emem {e : V × V} (he : e ∈ edges W) :
      (e.1 ∈ W ∧ e.2 ∈ W) ∧ G.Adj e.1 e.2 := by
    simpa [edges] using he
  obtain ⟨S, hSW, h⟩ := select (W.disjSum ((edges W).disjSum F)) T a (by
    intro i hi
    rcases i with v | (e | X)
    · exact Finset.singleton_subset_iff.mpr (by simpa using hi)
    · have h' := emem (e := e) (by simpa using hi)
      simpa [T, Finset.insert_subset_iff] using h'.1
    · exact (hF X (by simpa using hi)).1)
  have hom {ι : Type} (B : Finset ι) (f : ι → Finset V) (k : ℕ) (w : ℝ)
      (hc : ∀ x ∈ B, (f x).card = k) :
      (∑ x ∈ B, w * p ^ (f x).card) = (B.card : ℝ) * (w * p^k) := by
    calc
      _ = ∑ _x ∈ B, w * p^k :=
        Finset.sum_congr rfl fun x hx => by rw [hc x hx]
      _ = _ := by simp [nsmul_eq_mul]
  have cnt {ι : Type} (B : Finset ι) (q : ι → Prop) [DecidablePred q] (w : ℝ) :
      (∑ x ∈ B, if q x then w else 0) = ((B.filter q).card : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hv : W.filter (fun v => ({v} : Finset V) ⊆ S) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    exact ⟨And.right, fun hv => ⟨hSW hv, hv⟩⟩
  have he : (edges W).filter (fun e => ({e.1,e.2} : Finset V) ⊆ S) = edges S := by
    ext e
    simp only [edges, Finset.mem_filter, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    aesop
  simp only [Finset.sum_disjSum] at h
  change
    (∑ v ∈ W, (1 : ℝ) * p ^ ({v} : Finset V).card) +
        ((∑ e ∈ edges W, (-b) * p ^ ({e.1,e.2} : Finset V).card) +
          ∑ X ∈ F, (-1 : ℝ) * p ^ X.card) ≤
      (∑ v ∈ W, if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0) +
        ((∑ e ∈ edges W, if ({e.1,e.2} : Finset V) ⊆ S then -b else 0) +
          ∑ X ∈ F, if X ⊆ S then (-1 : ℝ) else 0) at h
  have hfSum : (∑ X ∈ F, (-1 : ℝ) * p ^ X.card) =
      (F.card : ℝ) * (-1 * p^t) :=
    hom F (fun X => X) t (-1) (fun X hX => (hF X hX).2)
  rw [hom (edges W) (fun e => {e.1,e.2}) 2 (-b)
      (fun e he => by simp [(emem he).2.ne]), hfSum,
    cnt W (fun v => ({v} : Finset V) ⊆ S) 1, hv,
    cnt (edges W) (fun e => ({e.1,e.2} : Finset V) ⊆ S) (-b), he,
    cnt F (fun X => X ⊆ S) (-1), hedge W, hedge S] at h
  simp only [Finset.card_singleton, pow_one, one_mul, Finset.sum_const,
    nsmul_eq_mul] at h
  exact ⟨S, hSW, by linarith only [h]⟩

theorem thinning_prune {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (b : ℝ) (hb : 0 ≤ b) :
    ∃ R ⊆ S,
      (S.card : ℝ) - b * (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) ≤ R.card ∧
      ∀ v ∈ R, b * ((R.filter (G.Adj v)).card : ℝ) ≤ 1 := by
  classical
  let d (v : V) : ℝ := (S.filter (G.Adj v)).card
  let R := S.filter fun v => b * d v ≤ 1
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hR : (R.card : ℝ) = ∑ v ∈ S, if b * d v ≤ 1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [R]
  have hsum : (∑ _v ∈ S, (1 : ℝ)) ≤
      ∑ v ∈ S, ((if b * d v ≤ 1 then (1 : ℝ) else 0) + b * d v) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h : b * d v ≤ 1
    · simp only [if_pos h]
      have hd : 0 ≤ d v := Nat.cast_nonneg _
      linarith only [mul_nonneg hb hd]
    · simp only [if_neg h, zero_add]
      exact le_of_lt (lt_of_not_ge h)
  rw [Finset.sum_add_distrib, ← hR, ← Finset.mul_sum] at hsum
  have hsize : (S.card : ℝ) ≤ R.card + b * ∑ v ∈ S, d v := by simpa using hsum
  refine ⟨R, hRS, ?_, ?_⟩
  · change (S.card : ℝ) - b * (∑ v ∈ S, d v) ≤ R.card
    linarith only [hsize]
  · intro v hv
    have hc : (R.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
      Finset.card_le_card fun _ h => Finset.mem_filter.mpr
        ⟨hRS (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb).trans
      (show b * d v ≤ 1 from (Finset.mem_filter.mp hv).2)



end Problem
