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

namespace BookCap

def Ind {V : Type} (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ y ∈ Q, ∀ z ∈ Q, ¬ G.Adj y z

theorem private_ramsey {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (m : ℕ)
    (ht : ∀ y ∈ T, Ind G (T.filter (G.Adj y)))
    (hs : ∀ Q ⊆ T, Ind G Q → Q.card ≤ m) :
    T.card ≤ m * (m + 1) := by
  classical
  let L := T.powerset.filter (Ind G)
  have memL (Q : Finset V) : Q ∈ L ↔ Q ⊆ T ∧ Ind G Q := by simp [L]
  have h0 : (∅ : Finset V) ∈ L := (memL _).mpr ⟨Finset.empty_subset _, by simp [Ind]⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image L Finset.card ⟨∅,h0⟩
  obtain ⟨hAT,hAI⟩ := (memL _).mp hA
  let cover (y : V) := insert y (T.filter (G.Adj y))
  have hcov : T ⊆ A.biUnion cover := by
    intro z hz
    by_cases hza : z ∈ A
    · exact Finset.mem_biUnion.mpr ⟨z,hza,Finset.mem_insert_self _ _⟩
    by_contra hn
    have hna : ∀ y ∈ A, ¬ G.Adj y z := by
      intro y hy he
      exact hn (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hz,he⟩)⟩)
    have hzi : Ind G (insert z A) := by
      intro i hi j hj
      rcases Finset.mem_insert.mp hi with ei | hia <;>
        rcases Finset.mem_insert.mp hj with ej | hja
      · simp [ei,ej]
      · rw [ei]
        exact fun e => hna j hja e.symm
      · rw [ej]
        exact hna i hia
      · exact hAI i hia j hja
    have hh := hmax (insert z A) ((memL _).mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hz,hAT⟩,hzi⟩)
    rw [Finset.card_insert_of_notMem hza] at hh
    omega
  calc
    _ ≤ (A.biUnion cover).card := Finset.card_le_card hcov
    _ ≤ ∑ y ∈ A, (cover y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ A, (m+1) := by
      apply Finset.sum_le_sum
      intro y hy
      have hh := hs (T.filter (G.Adj y)) (Finset.filter_subset _ _) (ht y (hAT hy))
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right hh _)
    _ = A.card * (m+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hs A hAT hAI)

theorem private_mass {A V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset A) (T : A → Finset V) (m D Z : ℕ)
    (ht : ∀ i ∈ S, ∀ y ∈ T i, Ind G ((T i).filter (G.Adj y)))
    (hD : ∀ i ∈ S, (T i).card ≤ D)
    (htail : ∀ F ⊆ S, (∀ i ∈ F, ∃ Q ⊆ T i, Ind G Q ∧ m < Q.card) →
      F.card * 2^(m+1) ≤ Z) :
    (∑ i ∈ S, (T i).card) * 2^(m+1) ≤
      S.card * (m*(m+1)) * 2^(m+1) + D * Z := by
  classical
  let bad (i : A) := m*(m+1) < (T i).card
  let F := S.filter bad
  have hb : F.card * 2^(m+1) ≤ Z := by
    apply htail F (Finset.filter_subset _ _)
    intro i hi
    obtain ⟨hiS,hbad⟩ := Finset.mem_filter.mp hi
    by_contra! h
    exact (Nat.not_lt_of_ge (private_ramsey G (T i) m (ht i hiS) h)) hbad
  have hsum : (∑ i ∈ S, (T i).card) ≤
      S.card * (m*(m+1)) + F.card * D := by
    calc
      _ ≤ ∑ i ∈ S, (m*(m+1) + if bad i then D else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : bad i
        · rw [if_pos h]
          exact (hD i hi).trans (Nat.le_add_left _ _)
        · rw [if_neg h, add_zero]
          exact Nat.le_of_not_gt h
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [F]
  calc
    _ ≤ (S.card * (m*(m+1)) + F.card * D) * 2^(m+1) := Nat.mul_le_mul_right _ hsum
    _ = S.card * (m*(m+1)) * 2^(m+1) + D * (F.card * 2^(m+1)) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _

theorem link_charge {A V : Type} [DecidableEq V] (N : Finset V) (S : Finset A)
    (T : A → Finset V) (mult : V → ℕ) (D : ℕ)
    (hm : ∀ y ∈ N, mult y ≤ D) (hs : ∀ i ∈ S, T i ⊆ N) :
    ∑ y ∈ N, mult y * (S.filter (fun i => y ∈ T i)).card ≤
      D * ∑ i ∈ S, (T i).card := by
  classical
  calc
    _ ≤ ∑ y ∈ N, D * (S.filter (fun i => y ∈ T i)).card :=
      Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ (hm y hy)
    _ = D * ∑ y ∈ N, ∑ i ∈ S, (if y ∈ T i then 1 else 0 : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_filter]
      simp
    _ = D * ∑ i ∈ S, (T i).card := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      have he : N.filter (fun y => y ∈ T i) = T i := by
        ext y
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨hs i hi h, h⟩⟩
      rw [← Finset.sum_filter, he]
      simp

end BookCap



end Problem
