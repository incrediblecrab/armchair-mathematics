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

-- library carried over from clique-free-independence-v3-r1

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

open scoped BigOperators

/-- An independent batch outside a maximum independent set admits a large induced
matching into that set, even after reserving blockers. Only the number of
*unreserved* blockers per page enters the multiplicative cost. For a book,
one can reserve all blockers adjacent to its spine. -/
theorem reserved_induced_blocker_matching
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I S R : Finset V) (K : ℕ)
    (hI : (I : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hmax : ∀ A : Finset V, (A : Set V).Pairwise (fun a b => ¬ G.Adj a b) →
      A.card ≤ I.card)
    (hS : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hdis : Disjoint S I)
    (hK : ∀ y ∈ S, ((I \ R).filter (G.Adj y)).card ≤ K) :
    ∃ M : Finset (V × V),
      (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ I \ R ∧ G.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ G.Adj e.1 f.2) ∧
      S.card ≤ 2 * R.card + 4 * K * M.card := by
  classical
  have hall (A : Finset V) (hA : A ⊆ S) :
      A.card ≤ (I.filter (fun i => ∃ a ∈ A, G.Adj a i)).card := by
    let B := I.filter (fun i => ∃ a ∈ A, G.Adj a i)
    have hBI : B ⊆ I := Finset.filter_subset _ _
    have far {a i : V} (ha : a ∈ A) (hi : i ∈ I \ B) : ¬ G.Adj a i := by
      intro hadj
      exact (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, a, ha, hadj⟩)
    have hd : Disjoint A (I \ B) := Finset.disjoint_left.mpr
      fun _ ha hi => Finset.disjoint_left.mp hdis (hA ha) (Finset.mem_sdiff.mp hi).1
    have hu := hmax (A ∪ (I \ B)) (by
      intro a ha b hb hne
      rcases Finset.mem_union.mp ha with ha | ha <;>
        rcases Finset.mem_union.mp hb with hb | hb
      · exact hS (hA ha) (hA hb) hne
      · exact far ha hb
      · exact fun h => far hb ha (G.symm h)
      · exact hI (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hne)
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hBI] at hu
    change A.card ≤ B.card
    have := Finset.card_le_card hBI
    omega
  let Good (A C : Finset V) (M : Finset (V × V)) : Prop :=
    (∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ I \ C ∧ G.Adj e.1 e.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ G.Adj e.1 f.2)
  have go : ∀ n : ℕ, ∀ A C : Finset V, A.card = n → A ⊆ S → R ⊆ C →
      ∃ M, Good A C M ∧ A.card ≤ 2 * C.card + 4 * K * M.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A C hn hAS hRC
      by_cases hsmall : A.card ≤ 2 * C.card
      · exact ⟨∅, by simp [Good], by simpa using hsmall⟩
      let N := I.filter (fun i => ∃ a ∈ A, G.Adj a i)
      let Q := N \ C
      have hN : A.card ≤ N.card := hall A hAS
      have hNQ : N.card ≤ Q.card + C.card := by
        apply le_trans (Finset.card_le_card (show N ⊆ Q ∪ C from ?_))
          (Finset.card_union_le Q C)
        intro i hi
        by_cases hc : i ∈ C
        · exact Finset.mem_union.mpr (Or.inr hc)
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi, hc⟩))
      have hQI : Q ⊆ I \ R := by
        intro i hi
        have hh := Finset.mem_sdiff.mp hi
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hh.1).1, fun hr => hh.2 (hRC hr)⟩
      have degree (y : V) (hy : y ∈ A) (P : Finset V) (hP : P ⊆ I \ R) :
          (P.filter (G.Adj y)).card ≤ K := by
        apply le_trans (Finset.card_le_card ?_) (hK y (hAS hy))
        intro i hi
        exact Finset.mem_filter.mpr ⟨hP (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      have hsum : (∑ i ∈ Q, (A.filter (fun y => G.Adj y i)).card) ≤ A.card * K := by
        calc
          _ = ∑ y ∈ A, (Q.filter (G.Adj y)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
          _ ≤ ∑ _y ∈ A, K := Finset.sum_le_sum fun y hy => degree y hy Q hQI
          _ = _ := by simp
      have hbig : A.card ≤ 2 * Q.card := by omega
      have hposQ : 0 < Q.card := by omega
      have low : ∃ i ∈ Q, (A.filter (fun y => G.Adj y i)).card ≤ 2 * K := by
        by_contra! hno
        have hbound : Q.card * (2 * K + 1) ≤
            ∑ i ∈ Q, (A.filter (fun y => G.Adj y i)).card := calc
          _ = ∑ _i ∈ Q, (2 * K + 1) := by simp
          _ ≤ _ := Finset.sum_le_sum fun i hi => Nat.succ_le_of_lt (hno i hi)
        have hbad := (hbound.trans hsum).trans (Nat.mul_le_mul_right K hbig)
        nlinarith only [hbad, hposQ]
      obtain ⟨i, hi, hci⟩ := low
      have hiN : i ∈ N := (Finset.mem_sdiff.mp hi).1
      obtain ⟨hiI, y, hy, hyi⟩ := Finset.mem_filter.mp hiN
      let E := A.filter (fun v => G.Adj v i)
      let L := (I \ C).filter (G.Adj y)
      have hEA : E ⊆ A := Finset.filter_subset _ _
      have hyE : y ∈ E := Finset.mem_filter.mpr ⟨hy, hyi⟩
      have hposE : 0 < E.card := Finset.card_pos.mpr ⟨y, hyE⟩
      have heq := Finset.card_sdiff_of_subset hEA
      have hle := Finset.card_le_card hEA
      have hlt : (A \ E).card < n := by omega
      obtain ⟨M, hg, hm⟩ := ih _ hlt (A \ E) (C ∪ L) rfl
        (fun _ h => hAS (Finset.mem_sdiff.mp h).1)
        (fun _ h => Finset.mem_union.mpr (Or.inl (hRC h)))
      have hnot : (y, i) ∉ M := fun h =>
        (Finset.mem_sdiff.mp (hg.1 _ h).1).2 hyE
      refine ⟨insert (y, i) M, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨hy, Finset.mem_sdiff.mpr ⟨hiI, (Finset.mem_sdiff.mp hi).2⟩, hyi⟩
        · obtain ⟨ha, hb, hab⟩ := hg.1 e he
          have hb' := Finset.mem_sdiff.mp hb
          exact ⟨(Finset.mem_sdiff.mp ha).1, Finset.mem_sdiff.mpr
            ⟨hb'.1, fun hc => hb'.2 (Finset.mem_union.mpr (Or.inl hc))⟩, hab⟩
      · intro e he f hf hne
        rcases Finset.mem_insert.mp he with rfl | he <;>
          rcases Finset.mem_insert.mp hf with rfl | hf
        · exact (hne rfl).elim
        · intro hadj
          have hb := Finset.mem_sdiff.mp (hg.1 f hf).2.1
          apply hb.2
          apply Finset.mem_union.mpr
          right
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hb.1, fun hc => hb.2 (Finset.mem_union.mpr (Or.inl hc))⟩, hadj⟩
        · intro hadj
          have ha := Finset.mem_sdiff.mp (hg.1 e he).1
          exact ha.2 (Finset.mem_filter.mpr ⟨ha.1, hadj⟩)
        · exact hg.2 e he f hf hne
      · have hL : L.card ≤ K := degree y hy (I \ C) (by
          intro j hj
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
            fun hr => (Finset.mem_sdiff.mp hj).2 (hRC hr)⟩)
        have hu := Finset.card_union_le C L
        have hE : E.card ≤ 2 * K := hci
        have hc : (insert (y, i) M).card = M.card + 1 := by simp [hnot]
        rw [hc, Nat.mul_succ]
        omega
  obtain ⟨M, hg, hc⟩ := go S.card S R rfl (fun _ h => h) (fun _ h => h)
  exact ⟨M, hg.1, hg.2, hc⟩



end Problem
