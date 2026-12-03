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

open scoped BigOperators in
set_option maxHeartbeats 2000000 in
/-- Transfer a hereditary partition bound on the covered neighbors `H` to the
uniform independent set of the entire graph. The exceptional neighbors `L`
cost only the sum of their individual occupancies, not `2 ^ L.card`. -/
theorem exceptional_neighbors_occupancy_moment
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) (H L : Finset V)
    (hcover : ∀ v, G.Adj x v → v ∈ H ∨ v ∈ L) (z : ℝ) :
    let F := fun U : Finset V => U.powerset.filter
      (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)
    let S := F Finset.univ
    let C := fun v : V => S.filter (fun s => v ∈ s)
    (∀ U ⊆ H, (∑ t ∈ F U, z ^ t.card) ^ 2 ≤ ((F U).card : ℝ)) →
      (∑ s ∈ S, z ^ (s ∩ H).card) ^ 2 ≤
        (S.card : ℝ) * (2 * ((C x).card : ℝ) + ∑ v ∈ L, ((C v).card : ℝ)) := by
  classical
  intro F S C hlocal
  have memF {U s : Finset V} :
      s ∈ F U ↔ s ⊆ U ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  let O := F (Finset.univ \ H)
  let E := fun J : Finset V => S.filter (fun s => s \ H = J)
  let g := fun J : Finset V => ∑ s ∈ E J, z ^ (s ∩ H).card
  have fiber (J : Finset V) (hJ : J ∈ O) : (g J) ^ 2 ≤ ((E J).card : ℝ) := by
    let U := H.filter (fun v => ∀ j ∈ J, ¬ G.Adj v j)
    have jh {v : V} (hv : v ∈ J) : v ∉ H :=
      (Finset.mem_sdiff.mp ((memF.mp hJ).1 hv)).2
    have th {T : Finset V} (ht : T ∈ F U) {v : V} (hv : v ∈ T) : v ∈ H :=
      (Finset.mem_filter.mp ((memF.mp ht).1 hv)).1
    have inter (T : Finset V) (ht : T ∈ F U) : (T ∪ J) ∩ H = T := by
      ext v
      have h₁ : v ∈ T → v ∈ H := fun hv => th ht hv
      have h₂ : v ∈ J → v ∉ H := fun hv => jh hv
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have image_eq : E J = (F U).image (fun T => T ∪ J) := by
      ext s
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs, he⟩
        have js : J ⊆ s := by
          rw [← he]
          exact fun _ h => (Finset.mem_sdiff.mp h).1
        refine ⟨s ∩ H, memF.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v hv
          obtain ⟨hvs, hvh⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_filter.mpr
            ⟨hvh, fun j hj => (memF.mp hs).2 v hvs j (js hj)⟩
        · intro a ha b hb
          exact (memF.mp hs).2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        · rw [← he]
          ext v
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
      · rintro ⟨T, ht, rfl⟩
        constructor
        · apply memF.mpr
          refine ⟨Finset.subset_univ _, ?_⟩
          intro a ha b hb
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact (memF.mp ht).2 a ha b hb
          · exact (Finset.mem_filter.mp ((memF.mp ht).1 ha)).2 b hb
          · exact fun e => (Finset.mem_filter.mp ((memF.mp ht).1 hb)).2 a ha e.symm
          · exact (memF.mp hJ).2 a ha b hb
        · ext v
          have h₁ : v ∈ T → v ∈ H := fun hv => th ht hv
          have h₂ : v ∈ J → v ∉ H := fun hv => jh hv
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
    have sums (f : Finset V → ℝ) :
        ∑ s ∈ E J, f s = ∑ T ∈ F U, f (T ∪ J) := by
      rw [image_eq, Finset.sum_image]
      intro T ht R hr he
      simpa only [inter T ht, inter R hr] using congrArg (fun s : Finset V => s ∩ H) he
    have cards : ((E J).card : ℝ) = ((F U).card : ℝ) := by
      simpa using sums (fun _ => (1 : ℝ))
    have weights : g J = ∑ T ∈ F U, z ^ T.card := by
      change (∑ s ∈ E J, z ^ (s ∩ H).card) = _
      rw [sums]
      exact Finset.sum_congr rfl (fun T ht => by rw [inter T ht])
    rw [weights, cards]
    exact hlocal U (Finset.filter_subset _ _)
  have grouped (f : Finset V → ℝ) :
      ∑ J ∈ O, ∑ s ∈ E J, f s = ∑ s ∈ S, f s := by
    simp only [E, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have hm : s \ H ∈ O := memF.mpr
      ⟨fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩,
       fun a ha b hb => (memF.mp hs).2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1⟩
    simp [hm]
  have total : ∑ J ∈ O, ((E J).card : ℝ) = (S.card : ℝ) := by
    simpa using grouped (fun _ => (1 : ℝ))
  have os : O ⊆ S := fun _ hs => memF.mpr ⟨Finset.subset_univ _, (memF.mp hs).2⟩
  let Q := O.filter (fun s => x ∉ s ∧ ∀ v ∈ L, v ∉ s)
  have ins (s : Finset V) (hs : s ∈ Q) : insert x s ∈ C x := by
    obtain ⟨ho, _, hl⟩ := Finset.mem_filter.mp hs
    have nonadj {w : V} (hw : w ∈ s) : ¬ G.Adj x w := by
      intro e
      rcases hcover w e with h | h
      · exact (Finset.mem_sdiff.mp ((memF.mp ho).1 hw)).2 h
      · exact hl w h hw
    apply Finset.mem_filter.mpr
    refine ⟨memF.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact fun e => e.ne rfl
    · exact nonadj hb
    · exact fun e => nonadj ha e.symm
    · exact (memF.mp ho).2 a ha b hb
  have qc : Q.card ≤ (C x).card := calc
    _ = (Q.image (fun s => insert x s)).card := by
      symm
      apply Finset.card_image_of_injOn
      intro s hs t ht he
      have hxs : x ∉ s := (Finset.mem_filter.mp hs).2.1
      have hxt : x ∉ t := (Finset.mem_filter.mp ht).2.1
      simpa [hxs, hxt] using congrArg (fun u : Finset V => u.erase x) he
    _ ≤ _ := Finset.card_le_card (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      exact ins s hs)
  have cover : O ⊆ (Q ∪ C x) ∪ L.biUnion C := by
    intro s hs
    by_cases hx : x ∈ s
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨os hs, hx⟩))))
    by_cases hl : ∃ v ∈ L, v ∈ s
    · obtain ⟨v, hv, hvs⟩ := hl
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨v, hv, Finset.mem_filter.mpr ⟨os hs, hvs⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hs, hx, fun v hv hvs => hl ⟨v, hv, hvs⟩⟩))))
  have oc : O.card ≤ 2 * (C x).card + ∑ v ∈ L, (C v).card := by
    have h₁ := Finset.card_le_card cover
    have h₂ := Finset.card_union_le (Q ∪ C x) (L.biUnion C)
    have h₃ := Finset.card_union_le Q (C x)
    have h₄ : (L.biUnion C).card ≤ ∑ v ∈ L, (C v).card := by
      apply Finset.card_biUnion_le
    omega
  calc
    _ = (∑ J ∈ O, g J) ^ 2 := by
      rw [show ∑ J ∈ O, g J = ∑ s ∈ S, z ^ (s ∩ H).card from
        grouped (fun s => z ^ (s ∩ H).card)]
    _ ≤ (O.card : ℝ) * ∑ J ∈ O, (g J) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) g
    _ ≤ (O.card : ℝ) * ∑ J ∈ O, ((E J).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)
    _ = (S.card : ℝ) * O.card := by rw [total, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast oc) (by positivity)



end Problem
