```lean
namespace ProductFold

theorem lacunary_sum {ι E : Type*} [NormedAddCommGroup E]
    (v : ι → E) (A : Finset ι) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ i ∈ A, ‖v i‖ ≤ M)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4 * ‖v i‖ ≤ ‖v j‖ ∨ 4 * ‖v j‖ ≤ ‖v i‖) :
    ‖∑ i ∈ A, v i‖ ≤ (4/3 : ℝ) * M ∧
    (∑ i ∈ A, ‖v i‖^2) ≤ (16/15 : ℝ) * M^2 ∧
    (5/12 : ℝ) * (∑ i ∈ A, ‖v i‖^2) ≤ ‖∑ i ∈ A, v i‖^2 ∧
    ‖∑ i ∈ A, v i‖^2 ≤ (5/3 : ℝ) * (∑ i ∈ A, ‖v i‖^2) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A M with
  | ind n ih =>
    by_cases h0 : A = ∅
    · rw [h0]
      simp only [Finset.sum_empty, norm_zero]
      exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A (fun j => ‖v j‖)
      (Finset.nonempty_iff_ne_empty.mpr h0)
    let B := A.erase i
    have memB {j} (hj : j ∈ B) : j ≠ i ∧ j ∈ A := Finset.mem_erase.mp hj
    have tail (j) (hj : j ∈ B) : ‖v j‖ ≤ ‖v i‖ / 4 := by
      obtain ⟨hne, hj'⟩ := memB hj
      rcases sep j hj' i hi hne with hh | hh
      · linarith
      · linarith [hmax j hj', norm_nonneg (v j)]
    have cardlt : B.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.erase_ssubset hi)
    obtain ⟨hnorm, hsq, _, hup⟩ := ih B.card cardlt B (‖v i‖ / 4)
      (by positivity) tail
      (fun j hj k hk => sep j (memB hj).2 k (memB hk).2) rfl
    let w := ∑ j ∈ B, v j
    let Q := ∑ j ∈ B, ‖v j‖^2
    change ‖w‖ ≤ _ at hnorm
    change Q ≤ _ at hsq
    change ‖w‖^2 ≤ (5/3 : ℝ)*Q at hup
    have he : (∑ j ∈ A, v j) = w + v i := (Finset.sum_erase_add _ _ hi).symm
    have he' : (∑ j ∈ A, ‖v j‖^2) = Q + ‖v i‖^2 := (Finset.sum_erase_add _ _ hi).symm
    rw [he, he']
    have U := norm_add_le w (v i)
    have T : ‖v i‖ ≤ ‖w + v i‖ + ‖w‖ := by
      simpa using norm_sub_le (w + v i) w
    have L := pow_le_pow_left₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖v i‖)
      (show (2/3 : ℝ)*‖v i‖ ≤ ‖w + v i‖ by linarith) 2
    have U2 := pow_le_pow_left₀ (norm_nonneg _) U 2
    have cross := mul_le_mul_of_nonneg_right
      (show ‖w‖ ≤ ‖v i‖/3 by linarith) (norm_nonneg (v i))
    have Msq := pow_le_pow_left₀ (norm_nonneg _) (bound i hi) 2
    exact ⟨by linarith [bound i hi], by nlinarith only [hsq, Msq],
      by nlinarith only [hsq, L], by nlinarith only [U2, hup, cross]⟩

theorem scale_witness (v : ℕ → ℝ) (N : ℕ) (a T s : ℝ)
    (hstart : v 0 = a) (ha : a ≤ s) (hT : 2*T ≤ s)
    (hstep : ∀ i < N, v (i+1) ≤ v i + a) (hend : T ≤ v N) :
    ∃ i ≤ N, T ≤ v i ∧ v i ≤ s := by
  by_cases h : T ≤ a
  · exact ⟨0, Nat.zero_le _, hstart.symm ▸ h, hstart.symm ▸ ha⟩
  induction N with
  | zero => exact ⟨0, le_rfl, hend, hstart.trans_le ha⟩
  | succ N ih =>
    by_cases hp : T ≤ v N
    · obtain ⟨i, hi, hl, hu⟩ := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hp
      exact ⟨i, hi.trans (Nat.le_succ _), hl, hu⟩
    · exact ⟨N+1, le_rfl, hend, by linarith [hstep N (Nat.lt_succ_self N)]⟩

theorem axis_multiplicity {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {ι : Type*} (I : Finset ι) (o : S) (p : ι → S) (s D : ℝ)
    (hs : 0 < s) (hD : 0 < D) (n : ℕ) (hn : 8*D < (2 : ℝ)^n)
    (haxis : ∀ i ∈ I, s/(4*D) ≤ dist (p i) o ∧ dist (p i) o ≤ s)
    (hmixed : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → dist (p i) o ≤ dist (p i) (p j)) :
    I.card ≤ b^n := by
  apply prism_pack_labels hb p (s/(8*D)) (by positivity) n o I
  · intro i hi
    apply (haxis i hi).2.trans_lt
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hn hs]
  · intro i hi j hj hij
    have e : 2*(s/(8*D)) = s/(4*D) := by field_simp <;> ring
    exact e.le.trans ((haxis i hi).1.trans (hmixed i hi j hj hij))

theorem interval_colors {ι : Type*} (A : Finset ι) (a u : ι → ℝ) (K : ℕ)
    (hab : ∀ i, a i ≤ u i)
    (cap : ∀ s : ℝ, (A.filter (fun i => a i ≤ s ∧ s ≤ u i)).card ≤ K+1) :
    ∃ c : ι → Fin (K+1), ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i = c j →
      u i < a j ∨ u j < a i := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases h0 : A = ∅
    · exact ⟨fun _ => 0, by simp [h0]⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A a
      (Finset.nonempty_iff_ne_empty.mpr h0)
    let B := A.erase i
    have memB {j} (hj : j ∈ B) : j ≠ i ∧ j ∈ A := Finset.mem_erase.mp hj
    have cardlt : B.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.erase_ssubset hi)
    have capB (s : ℝ) : (B.filter (fun j => a j ≤ s ∧ s ≤ u j)).card ≤ K+1 := by
      apply le_trans _ (cap s)
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨(memB hm).2, hp⟩
    obtain ⟨c, hc⟩ := ih B.card cardlt B capB rfl
    let N := B.filter (fun j => a i ≤ u j)
    have hins : insert i N ⊆ A.filter (fun j => a j ≤ a i ∧ a i ≤ u j) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_filter.mpr ⟨hi, le_rfl, hab _⟩
      · obtain ⟨hjB, hp⟩ := Finset.mem_filter.mp hj
        have hjA := (memB hjB).2
        exact Finset.mem_filter.mpr ⟨hjA, hmax j hjA, hp⟩
    have hiN : i ∉ N := fun h => (memB (Finset.mem_filter.mp h).1).1 rfl
    have hsz : N.card + 1 ≤ K+1 := by
      simpa [hiN] using (Finset.card_le_card hins).trans (cap (a i))
    have hlt : (N.image c).card < K+1 :=
      Finset.card_image_le.trans_lt (by omega)
    have fresh : ∃ t : Fin (K+1), t ∉ N.image c := by
      by_contra! h
      have hh : (Finset.univ : Finset (Fin (K+1))) ⊆ N.image c := fun t _ => h t
      have hh' : K+1 ≤ (N.image c).card := by simpa using Finset.card_le_card hh
      omega
    obtain ⟨t, ht⟩ := fresh
    have miss {j} (hj : j ∈ B) (he : c j = t) : u j < a i := by
      by_contra! h
      exact ht (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩, he⟩)
    refine ⟨fun j => if j = i then t else c j, ?_⟩
    intro j hj k hk hjk he
    by_cases hji : j = i
    · subst j
      have hki := Ne.symm hjk
      simp only [if_pos rfl, if_neg hki] at he
      exact Or.inr (miss (Finset.mem_erase.mpr ⟨hki, hk⟩) he.symm)
    by_cases hki : k = i
    · subst k
      simp only [if_neg hji, if_pos rfl] at he
      exact Or.inl (miss (Finset.mem_erase.mpr ⟨hji, hj⟩) he)
    · simp only [if_neg hji, if_neg hki] at he
      exact hc j (Finset.mem_erase.mpr ⟨hji,hj⟩) k
        (Finset.mem_erase.mpr ⟨hki,hk⟩) hjk he

end ProductFold
```
