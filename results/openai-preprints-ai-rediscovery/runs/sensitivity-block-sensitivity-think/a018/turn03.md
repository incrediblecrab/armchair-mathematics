```lean
namespace HereditaryGuardCount

open scoped BigOperators

variable {I : Type} [DecidableEq I]

private def box (d : I → I → ℤ) (A B : Finset I) : ℤ :=
  ∑ i ∈ A, ∑ j ∈ B, d i j

private theorem box_left (d : I → I → ℤ) {A B : Finset I}
    (h : Disjoint A B) (C : Finset I) :
    box d (A ∪ B) C = box d A C + box d B C := by
  simp only [box, Finset.sum_union h]

private theorem box_right (d : I → I → ℤ) {A B : Finset I}
    (h : Disjoint A B) (C : Finset I) :
    box d C (A ∪ B) = box d C A + box d C B := by
  simp only [box, Finset.sum_union h, Finset.sum_add_distrib]

private theorem glue (d : I → I → ℤ) (hz : ∀ i, d i i = 0)
    {K L R : Finset I} (hk : K.card ≤ 1)
    (hkl : Disjoint K L) (hkr : Disjoint K R) (hqr : Disjoint (K ∪ L) R)
    (cross : ∀ i ∈ L, ∀ j ∈ R, d i j + d j i ≤ 0) :
    box d ((K ∪ L) ∪ R) ((K ∪ L) ∪ R) ≤
      box d (K ∪ L) (K ∪ L) + box d (K ∪ R) (K ∪ R) := by
  have hzero : box d K K = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have e : i = j := Finset.card_le_one.mp hk i hi j hj
    simpa only [e] using hz j
  have hc : box d L R + box d R L ≤ 0 := by
    unfold box
    have flipSum : (∑ j ∈ R, ∑ i ∈ L, d j i) = ∑ i ∈ L, ∑ j ∈ R, d j i :=
      Finset.sum_comm
    rw [flipSum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i hi
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun j hj => cross i hi j hj
  simp only [box_left d hqr, box_right d hqr, box_left d hkl, box_right d hkl,
    box_left d hkr, box_right d hkr, hzero]
  linarith only [hc]

def Hereditary (S : Finset I) (w : I → I → ℕ) (a : ℕ) : Prop :=
  ∀ U ⊆ S, 2 ≤ U.card →
    (∃ H ⊆ U, H.card ≤ a ∧
      ∀ i ∈ U, i ∉ H → ∀ j ∈ U, j ≠ i → 1 ≤ w j i) ∨
    (∃ K L R : Finset I, U = (K ∪ L) ∪ R ∧ K.card ≤ 1 ∧
      L.Nonempty ∧ R.Nonempty ∧ Disjoint K L ∧ Disjoint K R ∧ Disjoint L R ∧
      ∀ i ∈ L, ∀ j ∈ R, 2 ≤ w i j + w j i)

/-- The total-incidence bound retains nonuniform endpoint capacities. -/
theorem incidence_lower (S : Finset I) (w : I → I → ℕ) (a : ℕ)
    (hneS : S.Nonempty) (diag : ∀ i, w i i = 0)
    (structureOn : Hereditary S w a) :
    ((S.card : ℤ) - a) * ((S.card : ℤ) - 1) ≤
      ∑ i ∈ S, ∑ j ∈ S, (w i j : ℤ) := by
  let d : I → I → ℤ := fun i j =>
    1 - (if j = i then 1 else 0) - (w j i : ℤ)
  have hz (i : I) : d i i = 0 := by simp [d, diag]
  have bound : ∀ n : ℕ, ∀ U : Finset I, U.card = n → U ⊆ S → U.Nonempty →
      box d U U ≤ (a : ℤ) * ((U.card : ℤ) - 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hn hUS hne
      by_cases htwo : 2 ≤ U.card
      · rcases structureOn U hUS htwo with
          ⟨H, hHU, hsize, rigid⟩ |
          ⟨K, L, R, hU, hk, hl, hr, hkl, hkr, hlr, hits⟩
        · have row (i : I) (hi : i ∈ U) :
              (∑ j ∈ U, d i j) ≤ if i ∈ H then ((U.card : ℤ) - 1) else 0 := by
            by_cases he : i ∈ H
            · rw [if_pos he]
              have hnon : 0 ≤ ∑ j ∈ U, (w j i : ℤ) :=
                Finset.sum_nonneg fun j _ => by positivity
              calc
                _ = (U.card : ℤ) - 1 - ∑ j ∈ U, (w j i : ℤ) := by
                  simp [d, Finset.sum_sub_distrib, hi]
                _ ≤ _ := by linarith only [hnon]
            · rw [if_neg he]
              apply Finset.sum_nonpos
              intro j hj
              by_cases e : j = i
              · subst j
                exact (hz i).le
              · have hp := rigid i hi he j hj e
                simp only [d, if_neg e, sub_zero]
                omega
          have filter_eq : U.filter (fun i => i ∈ H) = H := by
            ext i
            simp only [Finset.mem_filter]
            exact ⟨And.right, fun hi => ⟨hHU hi, hi⟩⟩
          calc
            box d U U ≤ ∑ i ∈ U, if i ∈ H then ((U.card : ℤ) - 1) else 0 :=
              Finset.sum_le_sum row
            _ = (H.card : ℤ) * ((U.card : ℤ) - 1) := by
              rw [← Finset.sum_filter, filter_eq] <;> simp [mul_sub] <;> ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by omega)
        · subst U
          have hqr : Disjoint (K ∪ L) R := Finset.disjoint_union_left.mpr ⟨hkr, hlr⟩
          have c₁ := Finset.card_union_of_disjoint hkl
          have c₂ := Finset.card_union_of_disjoint hkr
          have c₃ := Finset.card_union_of_disjoint hqr
          have lp := Finset.card_pos.mpr hl
          have rp := Finset.card_pos.mpr hr
          have sub₁ : K ∪ L ⊆ (K ∪ L) ∪ R := Finset.subset_union_left
          have sub₂ : K ∪ R ⊆ (K ∪ L) ∪ R := by
            intro i hi
            rcases Finset.mem_union.mp hi with hi | hi
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
            · exact Finset.mem_union_right _ hi
          have b₁ := ih (K ∪ L).card (by omega) (K ∪ L) rfl
            (fun _ hi => hUS (sub₁ hi)) (Finset.card_pos.mp (by omega))
          have b₂ := ih (K ∪ R).card (by omega) (K ∪ R) rfl
            (fun _ hi => hUS (sub₂ hi)) (Finset.card_pos.mp (by omega))
          have cross (i : I) (hi : i ∈ L) (j : I) (hj : j ∈ R) :
              d i j + d j i ≤ 0 := by
            have e : i ≠ j := by
              rintro rfl
              exact Finset.disjoint_left.mp hlr hi hj
            have hp := hits i hi j hj
            simp only [d, if_neg e, if_neg e.symm, sub_zero]
            omega
          have span : (((K ∪ L).card : ℤ) - 1) + (((K ∪ R).card : ℤ) - 1) ≤
              (((K ∪ L) ∪ R).card : ℤ) - 1 := by omega
          have budget := mul_le_mul_of_nonneg_left span (show 0 ≤ (a : ℤ) by positivity)
          rw [mul_add] at budget
          exact (glue d hz hk hkl hkr hqr cross).trans ((add_le_add b₁ b₂).trans budget)
      · have hp := Finset.card_pos.mpr hne
        have hone : U.card = 1 := by omega
        obtain ⟨i, he⟩ := Finset.card_eq_one.mp hone
        simp [he, box, hz]
  have upper := bound S.card S rfl (fun _ hi => hi) hneS
  have row (i : I) (hi : i ∈ S) :
      ∑ j ∈ S, d i j = (S.card : ℤ) - 1 - ∑ j ∈ S, (w j i : ℤ) := by
    simp [d, Finset.sum_sub_distrib, hi]
  have tr : (∑ i ∈ S, ∑ j ∈ S, (w j i : ℤ)) =
      ∑ j ∈ S, ∑ i ∈ S, (w j i : ℤ) := Finset.sum_comm
  have eqbox : box d S S = (S.card : ℤ) * ((S.card : ℤ) - 1) -
      ∑ i ∈ S, ∑ j ∈ S, (w i j : ℤ) := by
    calc
      box d S S = ∑ i ∈ S, ((S.card : ℤ) - 1 - ∑ j ∈ S, (w j i : ℤ)) :=
        Finset.sum_congr rfl row
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, tr]
  rw [eqbox] at upper
  linarith only [upper, sub_mul (S.card : ℤ) (a : ℤ) ((S.card : ℤ) - 1)]

theorem packing_le_of_hereditary_separator (S : Finset I) (w : I → I → ℕ)
    (a g : ℕ) (ha : 0 < a) (diag : ∀ i, w i i = 0)
    (cap : ∀ i ∈ S, ∑ j ∈ S, w i j ≤ g)
    (structureOn : ∀ U ⊆ S, 2 ≤ U.card →
      (∃ H ⊆ U, H.card ≤ a ∧
        ∀ i ∈ U, i ∉ H → ∀ j ∈ U, j ≠ i → 1 ≤ w j i) ∨
      (∃ K L R : Finset I, U = (K ∪ L) ∪ R ∧ K.card ≤ 1 ∧
        L.Nonempty ∧ R.Nonempty ∧ Disjoint K L ∧ Disjoint K R ∧ Disjoint L R ∧
        ∀ i ∈ L, ∀ j ∈ R, 2 ≤ w i j + w j i)) :
    S.card ≤ a + g := by
  by_contra! bad
  have hn : 0 < S.card := by omega
  have lower := incidence_lower S w a (Finset.card_pos.mp hn) diag structureOn
  have capZ (i : I) (hi : i ∈ S) : (∑ j ∈ S, (w i j : ℤ)) ≤ (g : ℤ) := by
    exact_mod_cast cap i hi
  have upper := Finset.sum_le_sum capZ
  simp only [Finset.sum_const, nsmul_eq_mul] at upper
  have gap : (a : ℤ) ≤ (S.card : ℤ) - 1 - (g : ℤ) := by omega
  have prod := mul_le_mul_of_nonneg_left gap (show 0 ≤ (S.card : ℤ) by positivity)
  have apos : 0 < (a : ℤ) := by exact_mod_cast ha
  nlinarith only [prod, lower, upper, apos]

end HereditaryGuardCount
```
