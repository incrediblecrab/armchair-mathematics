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

theorem mem_coreClosed {V : Type} {G : SimpleGraph V} {A I : Finset V} {x : V} :
    x ∈ coreClosed G A I ↔ x ∈ A ∧ (x ∈ I ∨ ∃ y ∈ I, G.Adj y x) := by
  classical
  simp [coreClosed]

theorem independent_expansion_core {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (L : ℝ) (hL : 0 ≤ L) :
    ∃ U ⊆ A, ((A \ U).card : ℝ) ≤ L * G.indepNum ∧
      ∀ J : Finset V, J ⊆ U → J.Nonempty → G.IsIndepSet (J : Set V) →
        L * J.card < (coreClosed G U J).card := by
  classical
  let F : Finset (Finset V) := A.powerset.filter fun (I : Finset V) =>
    G.IsIndepSet (I : Set V) ∧ ((coreClosed G A I).card : ℝ) ≤ L * I.card
  have he : (∅ : Finset V) ∈ F := by
    simp [F, coreClosed, SimpleGraph.isIndepSet_iff]
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card ⟨∅, he⟩
  have hi := (Finset.mem_filter.mp hI).2
  have hIA := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  let B := coreClosed G A I
  let U := A \ B
  have hBA : B ⊆ A := fun _ hx => (mem_coreClosed.mp hx).1
  have hUA : U ⊆ A := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hrem : A \ U = B := by
    ext x
    have hab : x ∈ B → x ∈ A := fun hx => hBA hx
    simp only [U, Finset.mem_sdiff]
    tauto
  refine ⟨U, hUA, ?_, ?_⟩
  · rw [hrem]
    exact hi.2.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hi.1.card_le_indepNum) hL)
  intro J hJU hne hJ
  by_contra! hcheap
  have haway (x : V) (hx : x ∈ J) :
      x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj y x := by
    have hu := Finset.mem_sdiff.mp (hJU hx)
    have hb : x ∉ coreClosed G A I := hu.2
    rw [mem_coreClosed] at hb
    exact ⟨fun h => hb ⟨hu.1, Or.inl h⟩,
      fun y hy ha => hb ⟨hu.1, Or.inr ⟨y, hy, ha⟩⟩⟩
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun x hi' hj => (haway x hj).1 hi'
  have hind : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact (G.isIndepSet_iff.mp hi.1) hx hy hxy
    · exact (haway y hy).2 x hx
    · exact fun h => (haway x hx).2 y hy h.symm
    · exact (G.isIndepSet_iff.mp hJ) hx hy hxy
  have hsplit : coreClosed G A (I ∪ J) ⊆ B ∪ coreClosed G U J := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Finset.mem_union_left _ hb
    apply Finset.mem_union_right
    obtain ⟨ha, hx'⟩ := mem_coreClosed.mp hx
    refine mem_coreClosed.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hb⟩, ?_⟩
    rcases hx' with hij | ⟨y, hy, hxy⟩
    · rcases Finset.mem_union.mp hij with hi' | hj
      · exact (hb (mem_coreClosed.mpr ⟨ha, Or.inl hi'⟩)).elim
      · exact Or.inl hj
    · rcases Finset.mem_union.mp hy with hi' | hj
      · exact (hb (mem_coreClosed.mpr ⟨ha, Or.inr ⟨y, hi', hxy⟩⟩)).elim
      · exact Or.inr ⟨y, hj, hxy⟩
  have hc : (coreClosed G A (I ∪ J)).card ≤ B.card + (coreClosed G U J).card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le ..)
  have hcR : ((coreClosed G A (I ∪ J)).card : ℝ) ≤
      (B.card : ℝ) + ((coreClosed G U J).card : ℝ) := by exact_mod_cast hc
  have hlarge : I ∪ J ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hIA (hJU.trans hUA)), hind, ?_⟩
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, mul_add]
    exact hcR.trans (add_le_add hi.2 hcheap)
  have hh := hmax _ hlarge
  rw [Finset.card_union_of_disjoint hd] at hh
  have := Finset.card_pos.mpr hne
  omega

theorem private_exit_pruning {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (J : Finset ι) (N : ι → Finset X) (a D : ℕ)
    (hD : ∀ i ∈ J, (N i).card ≤ D) :
    ∃ S ⊆ J, (J.biUnion N).card ≤ a * (J.card - S.card) + D * S.card ∧
      ∀ i ∈ S, a ≤ (N i \ (S.erase i).biUnion N).card := by
  classical
  let score (S : Finset ι) := (S.biUnion N).card + a * (J.card - S.card)
  have he : (∅ : Finset ι) ∈ J.powerset := Finset.mem_powerset.mpr (Finset.empty_subset _)
  obtain ⟨S, hS, hmax⟩ := J.powerset.exists_max_image score ⟨∅, he⟩
  have hs := Finset.mem_powerset.mp hS
  refine ⟨S, hs, ?_, ?_⟩
  · have hJ := hmax J (Finset.mem_powerset.mpr (fun _ hx => hx))
    change (J.biUnion N).card + a * (J.card - J.card) ≤
      (S.biUnion N).card + a * (J.card - S.card) at hJ
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at hJ
    have hd : (S.biUnion N).card ≤ D * S.card := calc
      _ ≤ ∑ i ∈ S, (N i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, D := Finset.sum_le_sum fun i hi => hD i (hs hi)
      _ = _ := by simp [Nat.mul_comm]
    omega
  · intro i hi
    have heS := (Finset.erase_subset i S).trans hs
    have h := hmax (S.erase i) (Finset.mem_powerset.mpr heS)
    change ((S.erase i).biUnion N).card + a * (J.card - (S.erase i).card) ≤
      (S.biUnion N).card + a * (J.card - S.card) at h
    have hstep : J.card - (S.erase i).card = (J.card - S.card) + 1 := by
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.mpr ⟨i, hi⟩
      have := Finset.card_le_card hs
      omega
    rw [hstep, Nat.mul_add, Nat.mul_one] at h
    have hsub : (S.erase i).biUnion N ⊆ S.biUnion N := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨j, (Finset.erase_subset i S) hj, hxj⟩
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    have hp : S.biUnion N \ (S.erase i).biUnion N ⊆ N i \ (S.erase i).biUnion N := by
      intro x hx
      obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hp
      refine Finset.mem_sdiff.mpr ⟨?_, hn⟩
      by_cases heq : j = i
      · simpa only [heq] using hxj
      · exact (hn (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨heq, hj⟩, hxj⟩)).elim
    have := Finset.card_le_card hp
    omega

noncomputable def fanNeighbors {V : Type} (G : SimpleGraph V) (U B : Finset V)
    (i : V) : Finset V := by
  classical
  exact U.filter fun x => x ∉ B ∧ G.Adj i x

theorem expanding_private_fan {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (U J B : Finset V) (a D : ℕ) (L : ℝ)
    (hexp : L * J.card < (coreClosed G U J).card)
    (hD : ∀ i ∈ J, (fanNeighbors G U B i).card ≤ D) :
    ∃ S ⊆ J, (L - 1 - a) * J.card - B.card < ((D : ℝ) - a) * S.card ∧
      ∀ i ∈ S, a ≤ (fanNeighbors G U B i \
        (S.erase i).biUnion (fanNeighbors G U B)).card := by
  classical
  let N := fanNeighbors G U B
  obtain ⟨S, hSJ, hm, hpriv⟩ := private_exit_pruning J N a D hD
  have hcover : coreClosed G U J ⊆ (J ∪ B) ∪ J.biUnion N := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb)
    obtain ⟨hu, hj | ⟨i, hi, hix⟩⟩ := mem_coreClosed.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hj)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hu, hb, hix⟩⟩
  have hc : (coreClosed G U J).card ≤ J.card + B.card + (J.biUnion N).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have hcR : ((coreClosed G U J).card : ℝ) ≤
      (J.card : ℝ) + B.card + (J.biUnion N).card := by exact_mod_cast hc
  have hmR : ((J.biUnion N).card : ℝ) ≤
      (a : ℝ) * ((J.card - S.card : ℕ) : ℝ) + (D : ℝ) * S.card := by exact_mod_cast hm
  rw [Nat.cast_sub (Finset.card_le_card hSJ)] at hmR
  refine ⟨S, hSJ, ?_, hpriv⟩
  linarith only [hexp, hcR, hmR]



end Problem
