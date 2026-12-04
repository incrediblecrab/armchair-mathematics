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

-- from e03/library/l00
private theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W, (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases h : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, h, by simp⟩
  push_neg at h
  obtain ⟨v, hv, hcost⟩ := h
  obtain ⟨U, hUR, hgood, hpaid⟩ := thinning_peel F L (W.erase v)
  refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hUR hx)).2, hgood, ?_⟩
  have hsub : (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
      (F.filter (fun C => C ⊆ W ∧ v ∈ C)) := by
    intro C hC
    obtain ⟨hCF, hCW, hCU⟩ := Finset.mem_filter.mp hC
    by_cases hvc : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, hvc⟩))
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hCF, ?_, hCU⟩)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hvc (e ▸ hx), hCW hx⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hu := Finset.card_le_card hUR
  have he := Finset.card_erase_of_mem hv
  have hd : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hpaid hcost
    _ = _ := by rw [hd, Nat.mul_succ]
termination_by W.card
decreasing_by
  change (W.erase v).card < W.card
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have he := Finset.card_erase_of_mem hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩

namespace BookEntropy

theorem cube_entropy {A : Type} (F : Finset A) (w : A → ℝ) (h : A → ℕ)
    (hw : ∀ i ∈ F, 0 ≤ w i)
    (hS : 0 < ∑ i ∈ F, w i)
    (hM : 0 < ∑ i ∈ F, w i * (2:ℝ)^(h i)) :
    let S := ∑ i ∈ F, w i
    let M := ∑ i ∈ F, w i * (2:ℝ)^(h i)
    M * Real.log (M / S) ≤
      Real.log 2 * ∑ i ∈ F, (w i * (2:ℝ)^(h i)) * (h i : ℝ) := by
  let S := ∑ i ∈ F, w i
  let v (i : A) := (2:ℝ)^(h i)
  let M := ∑ i ∈ F, w i * v i
  change M * Real.log (M / S) ≤ Real.log 2 * ∑ i ∈ F, w i * v i * (h i : ℝ)
  have hsp : 0 < S := hS
  have hmp : 0 < M := hM
  have hp (i : A) : 0 < v i := by dsimp [v]; positivity
  have hlog (i : A) : Real.log (v i) = (h i : ℝ) * Real.log 2 :=
    Real.log_pow _ _
  have aux (i : A) (hi : i ∈ F) :
      w i * v i * Real.log (M / S) - Real.log 2 * (w i * v i * (h i : ℝ)) ≤
        w i * (M / S) - w i * v i := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (div_pos hmp hsp) (hp i))
    rw [Real.log_div (div_pos hmp hsp).ne' (hp i).ne', hlog] at hh
    have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg (hw i hi) (hp i).le)
    calc
      _ = (w i * v i) * (Real.log (M / S) - (h i : ℝ) * Real.log 2) := by ring
      _ ≤ _ := hm
      _ = _ := by field_simp [(hp i).ne', hsp.ne'] <;> ring
  have hs := Finset.sum_le_sum aux
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at hs
  change M * Real.log (M / S) - Real.log 2 * (∑ i ∈ F, w i * v i * (h i : ℝ)) ≤
    S * (M / S) - M at hs
  have he : S * (M / S) = M := by field_simp
  linarith

theorem entropy_gap (S M K q : ℝ) (hS : 0 < S) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hq : 1 < q) (hs : q^2 * S ≤ 1) (he : M * Real.log (M/S) ≤ K) :
    M ≤ max (1/q) (K / Real.log q) := by
  by_cases hm : M ≤ 1/q
  · exact hm.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (Real.log_pos hq)).mpr
    have hqp : 0 < q := by linarith
    have hsq : q * S ≤ 1/q := by
      apply (le_div_iff₀ hqp).mpr
      nlinarith only [hs]
    have hratio : q ≤ M/S := (le_div_iff₀ hS).mpr (hsq.trans (le_of_not_ge hm))
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hqp hratio) hM).trans he

theorem subset_size_sum {V : Type} (W : Finset V) :
    (∑ K ∈ W.powerset, 2 * K.card) = 2^W.card * W.card := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert x W hx ih =>
    have hn (K : Finset V) (hk : K ∈ W.powerset) : x ∉ K :=
      fun h => hx (Finset.mem_powerset.mp hk h)
    have hd : Disjoint W.powerset (W.powerset.image (insert x)) := by
      apply Finset.disjoint_left.mpr
      intro K hk hi
      obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hi
      exact hn _ hk (Finset.mem_insert_self _ _)
    have he : (insert x W).powerset = W.powerset ∪ W.powerset.image (insert x) := by
      ext K
      constructor
      · intro hk
        have hsub := Finset.mem_powerset.mp hk
        by_cases h : x ∈ K
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨K.erase x, Finset.mem_powerset.mpr ?_, Finset.insert_erase h⟩
          intro y hy
          obtain ⟨hne,hyK⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (hsub hyK)).resolve_left hne
        · exact Finset.mem_union_left _ (Finset.mem_powerset.mpr (fun y hy =>
            (Finset.mem_insert.mp (hsub hy)).resolve_left (fun e => h (e ▸ hy))))
      · intro hk
        apply Finset.mem_powerset.mpr
        rcases Finset.mem_union.mp hk with h | h
        · exact (Finset.mem_powerset.mp h).trans (Finset.subset_insert _ _)
        · obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp h
          exact Finset.insert_subset_insert _ (Finset.mem_powerset.mp hj)
    have inj : Set.InjOn (insert x) (↑W.powerset : Set (Finset V)) := by
      intro A hA B hB hab
      simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase x) hab
    rw [he, Finset.sum_union hd, Finset.sum_image inj, ih, Finset.card_insert_of_notMem hx]
    have hs : (∑ K ∈ W.powerset, 2 * (insert x K).card) =
        ∑ K ∈ W.powerset, (2*K.card + 2) := by
      apply Finset.sum_congr rfl
      intro K hk
      rw [Finset.card_insert_of_notMem (hn K hk)]
      ring
    rw [hs, Finset.sum_add_distrib, ih, pow_succ]
    simp <;> ring

theorem endpoint_signature {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (u v : V) (hv : v ∉ I) :
    let C := Finset.univ.filter (fun y => G.Adj u y ∧ G.Adj v y)
    (∀ y ∈ I \ insert u (insert v C), ¬ G.Adj u y) ↔
      I.filter (G.Adj u) ⊆ I.filter (G.Adj v) := by
  classical
  dsimp only
  constructor
  · intro h y hy
    obtain ⟨hi,hu⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    by_contra hn
    have hyu : y ≠ u := hu.ne.symm
    have hyv : y ≠ v := fun e => hv (e ▸ hi)
    exact h y (Finset.mem_sdiff.mpr ⟨hi, by simp [hyu, hyv, hn]⟩) hu
  · intro h y hy hu
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hy
    have h' := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi,hu⟩))).2
    exact hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h'⟩)))

end BookEntropy



end Problem
