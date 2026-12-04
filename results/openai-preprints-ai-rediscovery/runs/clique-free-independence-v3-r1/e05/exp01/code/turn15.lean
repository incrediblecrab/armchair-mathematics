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

namespace IncScreen

private theorem pair_count {ι V : Type} (A : Finset ι) (B : Finset V)
    (N : ι → Finset V) (hsub : ∀ i ∈ A, N i ⊆ B)
    (hrect : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → x ∈ N j → y ∉ N j) :
    ∑ i ∈ A, (N i).card.choose 2 ≤ B.card.choose 2 := by
  classical
  let F := fun i => (N i).powersetCard 2
  have hd : (A : Set ι).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro S hSi hSj
    obtain ⟨hSi', hc⟩ := Finset.mem_powersetCard.mp hSi
    obtain ⟨hSj', _⟩ := Finset.mem_powersetCard.mp hSj
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    exact hrect i hi j hj hij x (hSi' hx) y (hSi' hy) hxy (hSj' hx) (hSj' hy)
  have hu : A.biUnion F ⊆ B.powersetCard 2 := by
    intro S hS
    obtain ⟨i,hi,hSi⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hSi
    exact Finset.mem_powersetCard.mpr ⟨fun x hx => hsub i hi (hs hx),hc⟩
  have h := Finset.card_le_card hu
  rw [Finset.card_biUnion hd, Finset.card_powersetCard] at h
  simpa only [F, Finset.card_powersetCard] using h

private theorem sq_pair (n : ℕ) : n^2 = 2 * n.choose 2 + n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show (n+1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    nlinarith

private theorem two_part_bound {ι V : Type} (A : Finset ι) (B : Finset V)
    (N : ι → Finset V) {b t : ℕ} (hA : A.card ≤ b) (hB : B.card ≤ b)
    (ht : b ≤ t^2) (hs : ∀ i ∈ A, N i ⊆ B)
    (hr : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      ∀ x ∈ N i, ∀ y ∈ N i, x ≠ y → x ∈ N j → y ∉ N j) :
    ∑ i ∈ A, (N i).card ≤ b*(t+1) := by
  have hp := pair_count A B N hs hr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℕ)) (fun i => (N i).card)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  let e := ∑ i ∈ A, (N i).card
  have hsq : e^2 ≤ A.card * (e + 2 * B.card.choose 2) := by
    apply hcs.trans
    apply Nat.mul_le_mul_left
    simp only [e, sq_pair, Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
  have hb : 2 * B.card.choose 2 ≤ b^2 := by
    have := Nat.pow_le_pow_left hB 2
    have := sq_pair B.card
    omega
  have hu : e^2 ≤ b * (e + b^2) :=
    hsq.trans (Nat.mul_le_mul hA (Nat.add_le_add_left hb e))
  by_contra! h
  change b*(t+1) < e at h
  have h₁ := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < e)
  have h₂ := Nat.mul_le_mul_left (b*t) (by nlinarith only [h] : b*t ≤ e)
  have h₃ := Nat.mul_le_mul_left (b^2) ht
  nlinarith only [hu,h₁,h₂,h₃]

open scoped Classical in
theorem link_arc_bound {I V : Type} (G : SimpleGraph V)
    (J : Finset I) (S : I → Finset V) (U : Finset V)
    (hU : U = J.biUnion S) (hdis : (J : Set I).PairwiseDisjoint S)
    {b t : ℕ} (hsize : ∀ i ∈ J, (S i).card ≤ b) (ht : b ≤ t^2)
    (hind : ∀ i ∈ J, G.IsIndepSet (S i : Set V))
    (hrect : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y →
      ∀ z ∈ S j, ∀ w ∈ S j, z ≠ w →
      G.Adj x z → G.Adj x w → G.Adj y z → ¬ G.Adj y w) :
    ∑ x ∈ U, (U.filter (G.Adj x)).card ≤ J.card^2 * (b*(t+1)) := by
  classical
  let N (j : I) (x : V) := (S j).filter (G.Adj x)
  have cover (x : V) : (U.filter (G.Adj x)).card ≤ ∑ j ∈ J, (N j x).card := by
    apply le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro z hz
    obtain ⟨hzU,hxz⟩ := Finset.mem_filter.mp hz
    rw [hU] at hzU
    obtain ⟨j,hj,hzj⟩ := Finset.mem_biUnion.mp hzU
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hzj,hxz⟩⟩
  have bound (i : I) (hi : i ∈ J) (j : I) (hj : j ∈ J) :
      ∑ x ∈ S i, (N j x).card ≤ b*(t+1) := by
    apply two_part_bound (S i) (S j) _ (hsize i hi) (hsize j hj) ht
      (fun x _ => Finset.filter_subset _ _)
    intro x hx y hy hxy z hz w hw hzw hz' hw'
    obtain ⟨hzj,hxz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hwj,hxw⟩ := Finset.mem_filter.mp hw
    by_cases hij : i = j
    · subst j
      exact hind i hi hx hzj hxz.ne hxz
    · exact hrect i hi j hj hij x hx y hy hxy z hzj w hwj hzw
        hxz hxw (Finset.mem_filter.mp hz').2 (Finset.mem_filter.mp hw').2
  calc
    _ ≤ ∑ x ∈ U, ∑ j ∈ J, (N j x).card := Finset.sum_le_sum (fun x _ => cover x)
    _ = ∑ i ∈ J, ∑ j ∈ J, ∑ x ∈ S i, (N j x).card := by
      rw [hU, Finset.sum_biUnion hdis]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ ≤ ∑ _i ∈ J, ∑ _j ∈ J, b*(t+1) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => bound i hi j hj))
    _ = _ := by simp [sq, Nat.mul_assoc]

end IncScreen



end Problem
