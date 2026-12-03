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

/-- A deficient exposed link forces many exceptional triangles, at every
degree threshold. With no low-low triangles, taking `j = 0` gives an
independent set of size at least `A.card / (K + 1)`. The blockers `B`
need not survive the exposure or the thinning. -/
theorem blocker_link_degree_tail {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (x : V) (A B : Finset V)
    (hA : ∀ u ∈ A, G.Adj x u) (hB : ∀ b ∈ B, G.Adj x b)
    (t K : ℕ) (ht : 0 < t) (hsize : B.card ≤ K * t) :
    let L := A.filter (fun u => (B.filter (G.Adj u)).card < t)
    ∃ S ⊆ A, (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
      ∀ j : ℕ, A.card ≤ (K + j + 1) * S.card +
        (L.filter (fun u => j < (L.filter (G.Adj u)).card)).card := by
  classical
  let L := A.filter (fun u => (B.filter (G.Adj u)).card < t)
  let H := A \ L
  let Ind (S : Finset V) := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v
  have maxSet (W : Finset V) :
      ∃ S ⊆ W, Ind S ∧ ∀ R ⊆ W, Ind R → R.card ≤ S.card := by
    let F := W.powerset.filter Ind
    have he : ∅ ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Ind]⟩
    obtain ⟨M, hm, hM⟩ := F.exists_max_image (fun R => R.card) ⟨_, he⟩
    obtain ⟨hMW, hi⟩ := Finset.mem_filter.mp hm
    exact ⟨M, Finset.mem_powerset.mp hMW, hi, fun R hRW hI =>
      hM R (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRW, hI⟩)⟩
  obtain ⟨S, hSA, hSI, hSmax⟩ := maxSet A
  have edge_ne {u v : V} (e : G.Adj u v) : u ≠ v := by
    rintro rfl
    simpa using e
  have common (b : V) (hb : b ∈ B) (u : V) (hu : u ∈ A) (hub : G.Adj u b)
      (v : V) (hv : v ∈ A) (hvb : G.Adj v b) : ¬ G.Adj u v := by
    intro huv
    have hxb := hB b hb
    have hxu := hA u hu
    have hxv := hA v hv
    apply hG ({x, b, u, v} : Finset V)
    constructor
    · intro i hi j hj hij
      change i ∈ ({x, b, u, v} : Finset V) at hi
      change j ∈ ({x, b, u, v} : Finset V) at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | assumption | exact G.symm (by assumption)
    · have h₁ : x ∉ ({b, u, v} : Finset V) := by
        simp [edge_ne hxb, edge_ne hxu, edge_ne hxv]
      have h₂ : b ∉ ({u, v} : Finset V) := by
        simp [edge_ne hub.symm, edge_ne hvb.symm]
      have h₃ : u ∉ ({v} : Finset V) := by simp [edge_ne huv]
      simp [h₁, h₂, h₃, edge_ne huv]
  have hLA : L ⊆ A := Finset.filter_subset _ _
  have hHigh : H.card ≤ K * S.card := by
    have count : H.card * t ≤ (K * S.card) * t := calc
      _ = ∑ _u ∈ H, t := by simp
      _ ≤ ∑ u ∈ H, (B.filter (G.Adj u)).card := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hu
        exact le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨ha, hlt⟩)
      _ = ∑ u ∈ H, ∑ b ∈ B, (if G.Adj u b then 1 else 0 : ℕ) := by
        simp [Finset.sum_boole]
      _ = ∑ b ∈ B, ∑ u ∈ H, (if G.Adj u b then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ b ∈ B, (H.filter (fun u => G.Adj u b)).card := by
        simp [Finset.sum_boole]
      _ ≤ ∑ _b ∈ B, S.card := by
        apply Finset.sum_le_sum
        intro b hb
        apply hSmax
        · intro u hu
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
        · intro u hu v hv
          obtain ⟨huH, hub⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvH, hvb⟩ := Finset.mem_filter.mp hv
          exact common b hb u (Finset.mem_sdiff.mp huH).1 hub
            v (Finset.mem_sdiff.mp hvH).1 hvb
      _ = B.card * S.card := by simp
      _ ≤ (K * t) * S.card := Nat.mul_le_mul_right _ hsize
      _ = _ := by ac_rfl
    by_contra! h
    exact (not_lt_of_ge count) (mul_lt_mul_of_pos_right h ht)
  refine ⟨S, hSA, hSI, ?_⟩
  intro j
  let R := L.filter (fun u => j < (L.filter (G.Adj u)).card)
  let W := L \ R
  have hRL : R ⊆ L := Finset.filter_subset _ _
  have hWL : W ⊆ L := fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨M, hMW, hMI, hMmax⟩ := maxSet W
  have hMS : M.card ≤ S.card := hSmax M (fun _ h => hLA (hWL (hMW h))) hMI
  let N (u : V) := insert u (L.filter (G.Adj u))
  have hcov : W ⊆ M.biUnion N := by
    intro v hv
    by_contra hn
    have hvm : v ∉ M := fun hm =>
      hn (Finset.mem_biUnion.mpr ⟨v, hm, Finset.mem_insert_self _ _⟩)
    have hna : ∀ u ∈ M, ¬ G.Adj u v := by
      intro u hu huv
      exact hn (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hWL hv, huv⟩)⟩)
    have hi : Ind (insert v M) := by
      intro a ha b hb e
      rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa using e
      · exact hna b hb e.symm
      · exact hna a ha e
      · exact hMI a ha b hb e
    have hsub : insert v M ⊆ W := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hv
      · exact hMW ha
    have bound := hMmax _ hsub hi
    have hc : (insert v M).card = M.card + 1 := by simp [hvm]
    omega
  have hlow : W.card ≤ (j + 1) * S.card := calc
    _ ≤ (M.biUnion N).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ M, (N u).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ M, (j + 1) := by
      apply Finset.sum_le_sum
      intro u hu
      obtain ⟨huL, huR⟩ := Finset.mem_sdiff.mp (hMW hu)
      have hd : (L.filter (G.Adj u)).card ≤ j :=
        le_of_not_gt fun h => huR (Finset.mem_filter.mpr ⟨huL, h⟩)
      have hn : u ∉ L.filter (G.Adj u) := by simp
      simpa [N, hn] using Nat.add_le_add_right hd 1
    _ = (j + 1) * M.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hMS
  have hhcard : H.card = A.card - L.card := Finset.card_sdiff_of_subset hLA
  have hwcard : W.card = L.card - R.card := Finset.card_sdiff_of_subset hRL
  have := Finset.card_le_card hLA
  have := Finset.card_le_card hRL
  change A.card ≤ (K + j + 1) * S.card + R.card
  rw [show K + j + 1 = K + (j + 1) by omega, Nat.add_mul]
  omega



end Problem
