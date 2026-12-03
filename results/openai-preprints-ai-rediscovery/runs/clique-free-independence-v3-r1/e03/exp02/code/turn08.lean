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

noncomputable def coreClosed {V : Type} (G : SimpleGraph V)
    (A I : Finset V) : Finset V := by
  classical
  exact A.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj y x

noncomputable def coreLoad {V : Type} (G : SimpleGraph V) (J : Finset V)
    (x : V) : ℕ := by
  classical
  exact ∑ y ∈ J, if G.Adj y x then 1 else 0

noncomputable def sparseExits {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b : ℕ) : Finset V := by
  classical
  exact ((coreClosed G U J) \ J).filter fun x => coreLoad G J x ≤ b

theorem coreLoad_swap {V : Type} (G : SimpleGraph V) (A J : Finset V) :
    ∑ x ∈ A, coreLoad G J x = ∑ y ∈ J, coreLoad G A y := by
  classical
  unfold coreLoad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : G.Adj y x
  · simp [h, h.symm]
  · have hh : ¬ G.Adj x y := fun e => h e.symm
    simp [h, hh]

theorem sparseExits_bound {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b D : ℕ) (hD : ∀ y ∈ J, coreLoad G U y ≤ D) :
    (b+1) * (coreClosed G U J).card ≤
      (b+1) * (J.card + (sparseExits G U J b).card) + J.card * D := by
  classical
  let X := coreClosed G U J
  let H := X.filter fun x => b < coreLoad G J x
  let W := sparseExits G U J b
  have hHU : H ⊆ U := by
    intro x hx
    have hX : x ∈ X := (Finset.mem_filter.mp hx).1
    exact (Finset.mem_filter.mp hX).1
  have hcover : X ⊆ (J ∪ W) ∪ H := by
    intro x hx
    by_cases hj : x ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
    by_cases hh : b < coreLoad G J x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hh⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hj⟩, Nat.le_of_not_gt hh⟩))
  have hc : X.card ≤ J.card + W.card + H.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hs : (b+1) * H.card ≤ J.card * D := calc
    _ = ∑ _x ∈ H, (b+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ H, coreLoad G J x := by
      exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ U, coreLoad G J x :=
      Finset.sum_le_sum_of_subset_of_nonneg hHU (fun _ _ _ => Nat.zero_le _)
    _ = ∑ y ∈ J, coreLoad G U y := coreLoad_swap G U J
    _ ≤ ∑ _y ∈ J, D := Finset.sum_le_sum hD
    _ = J.card * D := by simp
  change (b+1) * X.card ≤ (b+1) * (J.card + W.card) + J.card * D
  calc
    _ ≤ (b+1) * (J.card + W.card + H.card) := Nat.mul_le_mul_left _ hc
    _ = (b+1) * (J.card + W.card) + (b+1)*H.card := Nat.mul_add ..
    _ ≤ _ := Nat.add_le_add_left hs _

theorem expanding_sparseExits {V : Type} (G : SimpleGraph V) (U J : Finset V)
    (b D : ℕ) (L : ℝ) (hD : ∀ y ∈ J, coreLoad G U y ≤ D)
    (hexp : L * J.card < (coreClosed G U J).card)
    (hb : 2 * (D : ℝ) ≤ ((b : ℝ)+1) * (L-1)) :
    (L-1) * J.card < 2 * (sparseExits G U J b).card := by
  have h₁ : ((b : ℝ)+1) * (coreClosed G U J).card ≤
      ((b : ℝ)+1) * ((J.card : ℝ) + (sparseExits G U J b).card) +
        (J.card : ℝ) * D := by exact_mod_cast sparseExits_bound G U J b D hD
  have h₂ := mul_lt_mul_of_pos_left hexp (show 0 < (b : ℝ)+1 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (J.card : ℝ) by positivity)
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_left h (show 0 ≤ (b : ℝ)+1 by positivity)
  linarith only [h₁, h₂, h₃, h₄]

theorem volume_sample_cleanup {V : Type} (G : SimpleGraph V)
    (A : Finset V) (C : Finset (Finset V)) (b : ℕ)
    (hne : ∀ S ∈ C, S.Nonempty) :
    ∃ W ⊆ A, (∀ v ∈ W, coreLoad G W v ≤ b) ∧
      (∀ S ∈ C, ¬ S ⊆ W) ∧
      (b+1) * A.card ≤ (b+1) * (W.card + C.card) + ∑ v ∈ A, coreLoad G A v := by
  classical
  let pick (S : {S // S ∈ C}) : V := (hne S.1 S.2).choose
  let Z := C.attach.image pick
  let H := A.filter fun v => b < coreLoad G A v
  let W := A \ (Z ∪ H)
  have hWA : W ⊆ A := Finset.sdiff_subset
  have hZ : Z.card ≤ C.card := by
    simpa only [Z, Finset.card_attach] using (Finset.card_image_le (f := pick) (s := C.attach))
  refine ⟨W, hWA, ?_, ?_, ?_⟩
  · intro v hv
    have hd : coreLoad G A v ≤ b := by
      by_contra! h
      exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_union_right Z (Finset.mem_filter.mpr ⟨hWA hv, h⟩))
    apply le_trans _ hd
    unfold coreLoad
    exact Finset.sum_le_sum_of_subset_of_nonneg hWA (fun _ _ _ => Nat.zero_le _)
  · intro S hS hSW
    let i : {S // S ∈ C} := ⟨S, hS⟩
    have hi : pick i ∈ S := (hne S hS).choose_spec
    have hz : pick i ∈ Z := Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hSW hi)).2 (Finset.mem_union_left H hz)
  · have hsize : A.card ≤ W.card + C.card + H.card := by
      have h₁ := Finset.card_sdiff_add_card_inter A (Z ∪ H)
      have h₂ := Finset.card_le_card (Finset.inter_subset_right : A ∩ (Z ∪ H) ⊆ Z ∪ H)
      have h₃ := Finset.card_union_le Z H
      change A.card ≤ (A \ (Z ∪ H)).card + C.card + H.card
      omega
    have hmass : (b+1) * H.card ≤ ∑ v ∈ A, coreLoad G A v := calc
      _ = ∑ _v ∈ H, (b+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ H, coreLoad G A v :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
    calc
      _ ≤ (b+1) * (W.card + C.card + H.card) := Nat.mul_le_mul_left _ hsize
      _ = _ + (b+1) * H.card := Nat.mul_add ..
      _ ≤ _ := Nat.add_le_add_left hmass _



end Problem
