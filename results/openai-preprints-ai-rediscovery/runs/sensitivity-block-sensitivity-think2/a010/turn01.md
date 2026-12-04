```lean
namespace FractionalSeedKernel

open Finset
open scoped Classical

private theorem sparse_cone {K V : Type*} [Fintype K]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : K → V) (w : K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ q : K → ℝ, (∀ j, 0 ≤ q j) ∧
      (∀ j, 0 < q j → 0 < w j) ∧
      (∑ j, q j • v j) = (∑ j, w j • v j) ∧
      (univ.filter fun j => 0 < q j).card ≤ Module.finrank ℝ V := by
  classical
  let y := ∑ j, w j • v j
  let U := univ.filter fun j => 0 < w j
  let Q (n : ℕ) := ∃ (s : Finset K) (a : K → ℝ),
    s ⊆ U ∧ s.card = n ∧ (∀ j ∈ s, 0 ≤ a j) ∧ (∑ j ∈ s, a j • v j) = y
  have init : (∑ j ∈ U, w j • v j) = y := by
    apply sum_subset (subset_univ U)
    intro j hj hn
    have h : ¬ 0 < w j := fun h => hn (mem_filter.mpr ⟨hj, h⟩)
    simp [le_antisymm (le_of_not_gt h) (hw j)]
  have ex : ∃ n, Q n :=
    ⟨U.card, U, w, Finset.Subset.rfl, rfl, fun j _ => hw j, init⟩
  obtain ⟨s, a, hsU, hs, ha, hy⟩ := Nat.find_spec ex
  by_cases small : s.card ≤ Module.finrank ℝ V
  · let q (j : K) := if j ∈ s then a j else 0
    have sub : (univ.filter fun j => 0 < q j) ⊆ s := by
      intro j hj
      have hp := (mem_filter.mp hj).2
      by_contra hn
      simp [q, hn] at hp
    refine ⟨q, ?_, ?_, ?_, (card_le_card sub).trans small⟩
    · intro j
      by_cases hj : j ∈ s
      · simpa [q, hj] using ha j hj
      · simp [q, hj]
    · intro j hj
      exact (mem_filter.mp (hsU (sub (mem_filter.mpr ⟨mem_univ _, hj⟩)))).2
    · calc
        (∑ j, q j • v j) = ∑ j ∈ s, q j • v j :=
          (sum_subset (subset_univ s) (fun j _ hn => by simp [q, hn])).symm
        _ = ∑ j ∈ s, a j • v j := sum_congr rfl fun j hj => by simp [q, hj]
        _ = _ := hy
  · exfalso
    have hdep : ¬ LinearIndependent ℝ (fun j : ↥s => v j.val) := by
      intro h
      apply small
      simpa using h.fintype_card_le_finrank
    have dep : ∃ g : ↥s → ℝ, (∑ j, g j • v j.val) = 0 ∧ ∃ j, g j ≠ 0 := by
      by_contra! H
      apply hdep
      apply Fintype.linearIndependent_iff.mpr
      intro g hg
      first | exact H g hg | exact funext (H g hg)
    have posdep : ∃ g : ↥s → ℝ, (∑ j, g j • v j.val) = 0 ∧ ∃ j, 0 < g j := by
      obtain ⟨g, hg, j, hj⟩ := dep
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨fun i => -g i, ?_, j, neg_pos.mpr h⟩
        simp only [neg_smul, sum_neg_distrib, hg, neg_zero]
      · exact ⟨g, hg, j, h⟩
    obtain ⟨g, hg, j, hj⟩ := posdep
    let T := univ.filter fun i : ↥s => 0 < g i
    have hT : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    obtain ⟨u, hu, hleast⟩ := T.exists_min_image (fun i : ↥s => a i.val / g i) hT
    have hgu : 0 < g u := (mem_filter.mp hu).2
    let b := a u.val / g u
    have hb : 0 ≤ b := div_nonneg (ha _ u.property) hgu.le
    let d (i : K) := if hi : i ∈ s then g ⟨i, hi⟩ else 0
    let a' (i : K) := a i - b * d i
    have ha' (i : K) (hi : i ∈ s) : 0 ≤ a' i := by
      simp only [a', d, dif_pos hi]
      apply sub_nonneg.mpr
      by_cases h : 0 < g ⟨i, hi⟩
      · exact (le_div_iff₀ h).mp
          (hleast ⟨i, hi⟩ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_gt h)).trans (ha i hi)
    have hau : a' u.val = 0 := by
      simp only [a', d, dif_pos u.property, b, div_mul_cancel₀ _ hgu.ne', sub_self]
    have hd : (∑ i ∈ s, d i • v i) = 0 := by
      calc
        _ = ∑ i : ↥s, d i.val • v i.val :=
          (sum_attach s (fun i => d i • v i)).symm
        _ = ∑ i : ↥s, g i • v i.val := sum_congr rfl fun i _ => by simp [d, i.property]
        _ = 0 := hg
    have hy' : (∑ i ∈ s, a' i • v i) = y := by
      simp only [a', sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum,
        hd, smul_zero, sub_zero, hy]
    have hnew : Q (s.erase u.val).card := by
      refine ⟨s.erase u.val, a', (erase_subset _ _).trans hsU, rfl,
        fun i hi => ha' i ((erase_subset _ _) hi), ?_⟩
      calc
        _ = ∑ i ∈ s, a' i • v i := by
          apply sum_subset (erase_subset _ _)
          intro i hi hn
          have he : i = u.val := by
            by_contra h
            exact hn (mem_erase.mpr ⟨h, hi⟩)
          simp [he, hau]
        _ = y := hy'
    have low := Nat.find_min' ex hnew
    have hpos := card_pos.mpr (show s.Nonempty from ⟨u.val, u.property⟩)
    have he := card_erase_of_mem u.property
    omega

noncomputable def load {I J : Type*} [Fintype J] (B : J → Finset I)
    (p : J → ℝ) (i : I) : ℝ :=
  ∑ j, if i ∈ B j then p j else 0

private theorem total_load {I J : Type*} [Fintype I] [Fintype J]
    (B : J → Finset I) (p : J → ℝ) :
    (∑ i, load B p i) = ∑ j, ((B j).card : ℝ) * p j := by
  classical
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hf : (univ.filter fun i => i ∈ B j) = B j := by ext; simp
  rw [← sum_filter, hf]
  simp [nsmul_eq_mul]

private theorem count_pos {K : Type*} [Fintype K] (p : K → ℝ) :
    (univ.filter fun j => 0 < p j).card = ∑ j, if 0 < p j then 1 else 0 := by
  classical
  rw [← sum_filter]
  simp

/-- A strict unit-load fractional seed of rank `r` and mass above `k` needs
at most `r*k+1` original blocks. In particular the rank-three, mass-above-nine
search is complete on at most 28 blocks, hence at most 84 used coordinates.
Slack variables count the nonsaturated coordinates against the same dimension
bound as the positive blocks. -/
theorem sparse_excess {I J : Type*} [Fintype I] [Fintype J]
    (B : J → Finset I) (w : J → ℝ) (r k : ℕ)
    (hr : ∀ j, (B j).card ≤ r) (hw : ∀ j, 0 ≤ w j)
    (hload : ∀ i, load B w i ≤ 1) (hexcess : (k : ℝ) < ∑ j, w j) :
    ∃ p : J → ℝ, (∀ j, 0 ≤ p j) ∧ (∀ j, 0 < p j → 0 < w j) ∧
      (∀ i, load B p i ≤ 1) ∧ (k : ℝ) < ∑ j, p j ∧
      (univ.filter fun j => 0 < p j).card ≤ r*k+1 := by
  classical
  let M := ∑ j, w j
  let t := min M ((k : ℝ) + 1 / ((r : ℝ) + 1))
  have hk : (0 : ℝ) ≤ k := by positivity
  have hm : 0 < M := hk.trans_lt hexcess
  have ht : (k : ℝ) < t := lt_min hexcess (by dsimp; positivity)
  let a := t / M
  have ha : 0 ≤ a := div_nonneg (hk.trans ht.le) hm.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using
    (min_le_left M ((k : ℝ) + 1 / ((r : ℝ) + 1))))
  let w' (j : J) := a * w j
  have hm' : (∑ j, w' j) = t := by
    simp only [w', ← mul_sum]
    exact div_mul_cancel₀ _ hm.ne'
  have hl' (i : I) : load B w' i ≤ 1 := by
    have h : load B w' i = a * load B w i := by
      unfold load
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : i ∈ B j <;> simp [hj, w']
    rw [h]
    exact (mul_le_mul_of_nonneg_left (hload i) ha).trans (by simpa using ha1)
  let v : J ⊕ I → Option I → ℝ
    | .inl _, none => 1
    | .inl j, some i => if i ∈ B j then 1 else 0
    | .inr _, none => 0
    | .inr h, some i => if h = i then 1 else 0
  let z : J ⊕ I → ℝ := Sum.elim w' (fun i => 1 - load B w' i)
  have hz : ∀ b, 0 ≤ z b := by
    rintro (j | i)
    · exact mul_nonneg ha (hw j)
    · exact sub_nonneg.mpr (hl' i)
  obtain ⟨q, hq, hsub, heq, hcard⟩ := sparse_cone v z hz
  let p (j : J) := q (.inl j)
  have mass (c : J ⊕ I → ℝ) :
      (∑ b, c b • v b) none = ∑ j, c (.inl j) := by
    simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
  have coord (c : J ⊕ I → ℝ) (i : I) :
      (∑ b, c b • v b) (some i) = load B (fun j => c (.inl j)) i + c (.inr i) := by
    simp [Fintype.sum_sum_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
      load, mul_ite]
  have hpM : (∑ j, p j) = t := by
    have e := congrFun heq none
    rw [mass, mass] at e
    exact e.trans hm'
  have bal (i : I) : load B p i + q (.inr i) = 1 := by
    have e := congrFun heq (some i)
    rw [coord, coord] at e
    change load B p i + q (.inr i) = load B w' i + (1 - load B w' i) at e
    linarith
  refine ⟨p, fun j => hq (.inl j), ?_, ?_, hpM.symm ▸ ht, ?_⟩
  · intro j hj
    have h : 0 < a * w j := hsub (.inl j) hj
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha hn)) h
  · intro i
    linarith [bal i, hq (.inr i)]
  · let D := ∑ i : I, if 0 < q (.inr i) then 1 else (0 : ℕ)
    let N := ∑ i : I, if 0 < q (.inr i) then 0 else (1 : ℕ)
    have partition : D + N = Fintype.card I := by
      dsimp only [D, N]
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : I, (1 : ℕ) := by
          apply sum_congr rfl
          intro i _
          by_cases h : 0 < q (.inr i) <;> simp [h]
        _ = _ := by simp
    have hN : (N : ℝ) ≤ ∑ i, load B p i := by
      dsimp only [N]
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro i _
      by_cases h : 0 < q (.inr i)
      · simp only [if_pos h, Nat.cast_zero]
        exact sum_nonneg fun j _ => by
          by_cases hj : i ∈ B j <;> simp [hj, p, hq]
      · have he := le_antisymm (le_of_not_gt h) (hq (.inr i))
        simp only [if_neg h, Nat.cast_one]
        linarith [bal i]
    have bound : (∑ i, load B p i) ≤ (r : ℝ) * t := by
      rw [total_load, ← hpM, mul_sum]
      apply sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr j) (hq (.inl j))
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have frac : (r : ℝ) * (1 / ((r : ℝ) + 1)) < 1 := by
      rw [← mul_div_assoc, mul_one]
      apply (div_lt_iff₀ (by positivity : 0 < (r : ℝ) + 1)).mpr
      linarith
    have hreal : (N : ℝ) < (r : ℝ)*k+1 := by
      calc
        _ ≤ _ := hN.trans bound
        _ ≤ (r : ℝ) * ((k : ℝ) + 1 / ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hr0
        _ < _ := by rw [mul_add]; linarith
    have hn : N < r*k+1 := by exact_mod_cast hreal
    have rank : Module.finrank ℝ (Option I → ℝ) = Fintype.card I + 1 := by simp
    rw [rank, count_pos, Fintype.sum_sum_type] at hcard
    change (∑ j, if 0 < p j then 1 else (0 : ℕ)) + D ≤ Fintype.card I + 1 at hcard
    rw [count_pos]
    omega

end FractionalSeedKernel
```
