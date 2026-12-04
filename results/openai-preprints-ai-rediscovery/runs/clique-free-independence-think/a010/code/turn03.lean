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

/-- After trimming vertices with many blockers, every edge of a K₄-free graph
has a book with private leaves in the maximum independent set. The selected
pages also cover every blocker of the full book not adjacent to the spine. -/
set_option maxHeartbeats 1600000 in
theorem private_leaf_book_kernel
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I U : Finset V) (K D : ℕ)
    (h4 : G.CliqueFree 4)
    (hI : (I : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hmax : ∀ B : Finset V, (B : Set V).Pairwise (fun a b => ¬ G.Adj a b) →
      B.card ≤ I.card)
    (hD : ∀ i ∈ I, (U.filter (fun y => G.Adj y i)).card ≤ D) :
    ∃ W ⊆ U \ I, ((U \ I) \ W).card * (K + 1) ≤ I.card * D ∧
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v →
        let S := W.filter (fun y => G.Adj u y ∧ G.Adj v y)
        ∃ A ⊆ S, S.card ≤ (2 + A.card) * K ∧
          (∀ a ∈ A, ∃ i ∈ I, ¬ G.Adj u i ∧ ¬ G.Adj v i ∧ G.Adj a i ∧
            ∀ b ∈ A, b ≠ a → ¬ G.Adj b i) ∧
          ∀ i ∈ I, (∃ y ∈ S, G.Adj y i) →
            G.Adj u i ∨ G.Adj v i ∨ ∃ a ∈ A, G.Adj a i := by
  classical
  let W := (U \ I).filter (fun y => (I.filter (G.Adj y)).card ≤ K)
  let X := (U \ I) \ W
  have hW : W ⊆ U \ I := Finset.filter_subset _ _
  have small {y : V} (hy : y ∈ W) : (I.filter (G.Adj y)).card ≤ K :=
    (Finset.mem_filter.mp hy).2
  have heavy {y : V} (hy : y ∈ X) : K + 1 ≤ (I.filter (G.Adj y)).card := by
    obtain ⟨hyU, hn⟩ := Finset.mem_sdiff.mp hy
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
  refine ⟨W, hW, ?_, ?_⟩
  · change X.card * (K + 1) ≤ I.card * D
    calc
      _ = ∑ _y ∈ X, (K + 1) := by simp
      _ ≤ ∑ y ∈ X, (I.filter (G.Adj y)).card :=
        Finset.sum_le_sum fun _ hy => heavy hy
      _ = ∑ i ∈ I, (X.filter (fun y => G.Adj y i)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _i ∈ I, D := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_trans (Finset.card_le_card ?_) (hD i hi)
        intro y hy
        obtain ⟨hyX, hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyX).1).1, hyi⟩
      _ = _ := by simp
  · intro u hu v hv huv
    let S := W.filter (fun y => G.Adj u y ∧ G.Adj v y)
    have hSW : S ⊆ W := Finset.filter_subset _ _
    have hs : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
      intro a ha b hb hab hadj
      obtain ⟨_, hua, hva⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hub, hvb⟩ := Finset.mem_filter.mp hb
      have hc : G.IsClique (({u, v, a, b} : Finset V) : Set V) := by
        intro x hx z hz hxz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
        rcases hx with hx | hx | hx | hx <;>
          rcases hz with hz | hz | hz | hz <;> subst x <;> subst z <;>
          first | contradiction | assumption | exact huv.symm | exact hua.symm |
            exact hva.symm | exact hub.symm | exact hvb.symm | exact hadj.symm
      have hcard : ({u, v, a, b} : Finset V).card = 4 := by
        simp [huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab]
      exact h4 _ ⟨hc, hcard⟩
    let N := I.filter (fun i => ∃ y ∈ S, G.Adj y i)
    have hNI : N ⊆ I := Finset.filter_subset _ _
    have far {y i : V} (hy : y ∈ S) (hi : i ∈ I \ N) : ¬ G.Adj y i :=
      fun h => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, y, hy, h⟩)
    have hd : Disjoint S (I \ N) := Finset.disjoint_left.mpr
      fun _ hy hi => (Finset.mem_sdiff.mp (hW (hSW hy))).2 (Finset.mem_sdiff.mp hi).1
    have hsize : S.card ≤ N.card := by
      have h := hmax (S ∪ (I \ N)) (by
        intro x hx y hy hne
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact hs hx hy hne
        · exact far hx hy
        · exact fun hxy => far hy hx hxy.symm
        · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hNI] at h
      have := Finset.card_le_card hNI
      omega
    let J := I.filter (fun i => ¬ G.Adj u i ∧ ¬ G.Adj v i)
    let F (B : Finset V) := J.filter (fun i => ∃ a ∈ B, G.Adj a i)
    have ex : ∃ n : ℕ, ∃ B ⊆ S, B.card = n ∧ F S ⊆ F B :=
      ⟨S.card, S, fun _ h => h, rfl, fun _ h => h⟩
    obtain ⟨A, hAS, hAc, hcov⟩ := Nat.find_spec ex
    have cover (i : V) (hi : i ∈ I) (hn : ∃ y ∈ S, G.Adj y i) :
        G.Adj u i ∨ G.Adj v i ∨ ∃ a ∈ A, G.Adj a i := by
      by_cases hui : G.Adj u i
      · exact Or.inl hui
      by_cases hvi : G.Adj v i
      · exact Or.inr (Or.inl hvi)
      have hiS : i ∈ F S :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hui, hvi⟩, hn⟩
      exact Or.inr (Or.inr (Finset.mem_filter.mp (hcov hiS)).2)
    refine ⟨A, hAS, ?_, ?_, cover⟩
    · let B (y : V) := I.filter (G.Adj y)
      have hsub : N ⊆ (B u ∪ B v) ∪ A.biUnion B := by
        intro i hi
        obtain ⟨hiI, hin⟩ := Finset.mem_filter.mp hi
        rcases cover i hiI hin with hui | hvi | ⟨a, ha, hai⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hui⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, hvi⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hiI, hai⟩⟩)
      have hsum : (A.biUnion B).card ≤ A.card * K := calc
        _ ≤ ∑ a ∈ A, (B a).card := by first | exact Finset.card_biUnion_le | apply Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, K := Finset.sum_le_sum fun _ ha => small (hSW (hAS ha))
        _ = _ := by simp
      have h := hsize.trans (Finset.card_le_card hsub)
      have h₁ := Finset.card_union_le (B u ∪ B v) (A.biUnion B)
      have h₂ := Finset.card_union_le (B u) (B v)
      have hu' : (B u).card ≤ K := small hu
      have hv' : (B v).card ≤ K := small hv
      rw [Nat.add_mul]
      omega
    · intro a ha
      have hn : ¬ F S ⊆ F (A.erase a) := by
        intro hh
        have hmin := Nat.find_min' ex
          (show ∃ B ⊆ S, B.card = (A.erase a).card ∧ F S ⊆ F B from
            ⟨A.erase a, fun _ h => hAS (Finset.mem_erase.mp h).2, rfl, hh⟩)
        have hp := Finset.card_pos.mpr ⟨a, ha⟩
        have he := Finset.card_erase_of_mem ha
        omega
      obtain ⟨i, hiS, hnot⟩ : ∃ i ∈ F S, i ∉ F (A.erase a) := by
        by_contra! hall
        exact hn (fun i hi => hall i hi)
      obtain ⟨hiJ, c, hc, hci⟩ := Finset.mem_filter.mp (hcov hiS)
      have unique (b : V) (hb : b ∈ A) (hne : b ≠ a) : ¬ G.Adj b i :=
        fun hbi => hnot (Finset.mem_filter.mpr
          ⟨hiJ, b, Finset.mem_erase.mpr ⟨hne, hb⟩, hbi⟩)
      have hca : c = a := by
        by_contra hne
        exact unique c hc hne hci
      obtain ⟨hiI, hui, hvi⟩ := Finset.mem_filter.mp hiJ
      exact ⟨i, hiI, hui, hvi, hca ▸ hci, unique⟩



end Problem
