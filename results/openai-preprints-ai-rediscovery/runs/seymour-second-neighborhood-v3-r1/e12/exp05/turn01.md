```lean
namespace JointMask

variable {I G : Type} [Fintype I] [Fintype G] [Add G]

noncomputable def reach (A : I → I → Finset G) (a b : I) : Finset G := by
  classical
  exact Finset.univ.filter fun z =>
    z ∈ A a b ∨ ∃ (k : I) (s t : G), s ∈ A a k ∧ t ∈ A k b ∧ s + t = z

noncomputable def cut (A : I → I → Finset G) (i j : I) (D : Finset G)
    (a b : I) : Finset G := by
  classical
  exact if a = i ∧ b = j then A a b \ D else A a b

noncomputable def loss (A : I → I → Finset G) (i j : I) (D : Finset G)
    (a b : I) : ℕ := by
  classical
  exact (reach A a b \ reach (cut A i j D) a b).card

noncomputable def Q (A : I → I → Finset G) (a b : I) : ℚ :=
  2 * ((A a b).card : ℚ) - ((reach A a b).card : ℚ)

theorem reach_mono {A C : I → I → Finset G} (h : ∀ a b, C a b ⊆ A a b)
    (a b : I) : reach C a b ⊆ reach A a b := by
  classical
  intro z hz
  simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  rcases hz with hz | ⟨k,s,t,hs,ht,e⟩
  · exact Or.inl (h a b hz)
  · exact Or.inr ⟨k,s,t,h a k hs,h k b ht,e⟩

private theorem diff_count {S : Type} [DecidableEq S] (s t : Finset S) (ht : t ⊆ s) :
    (((s \ t).card : ℕ) : ℚ) + (t.card : ℚ) = s.card := by
  have hu : (s \ t) ∪ t = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : x ∈ t
    · simp [h, ht h]
    · simp [h]
  have hd : Disjoint (s \ t) t :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 h'
  have hn : (s \ t).card + t.card = s.card := by
    rw [← Finset.card_union_of_disjoint hd, hu]
  exact_mod_cast hn

theorem row_cut (A : I → I → Finset G) (i j : I) (D : Finset G)
    (hD : D ⊆ A i j) (x : I → ℚ) (a : I) [DecidableEq I] :
    (∑ b, Q (cut A i j D) a b * x b) =
      (∑ b, Q A a b * x b) + (∑ b, (loss A i j D a b : ℚ) * x b) -
        (if a = i then 2 * (D.card : ℚ) * x j else 0) := by
  classical
  have sub (p q : I) : cut A i j D p q ⊆ A p q := by
    by_cases h : p = i ∧ q = j
    · simpa only [cut, if_pos h] using (Finset.sdiff_subset : A p q \ D ⊆ A p q)
    · simp [cut,h]
  have entry (b : I) : Q (cut A i j D) a b * x b =
      Q A a b * x b + (loss A i j D a b : ℚ) * x b -
        (if a = i ∧ b = j then 2 * (D.card : ℚ) * x b else 0) := by
    have hr := diff_count (reach A a b) (reach (cut A i j D) a b) (reach_mono sub a b)
    change (loss A i j D a b : ℚ) + ((reach (cut A i j D) a b).card : ℚ) =
      ((reach A a b).card : ℚ) at hr
    unfold Q
    rw [← hr]
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := h
      have he := diff_count (A a b) D hD
      simp only [cut, and_self, if_true]
      rw [← he]
      ring
    · simp only [cut, if_neg h]
      ring
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  by_cases ha : a = i <;> simp [ha]

theorem lightest_descent (A : I → I → Finset G) (i j : I) (D : Finset G)
    (hD : D ⊆ A i j) (x : I → ℚ) (hx : ∀ b, 0 < x b)
    (light : ∀ b, x j ≤ x b)
    (strict : ∀ a, 0 < ∑ b, Q A a b * x b)
    (paid : 2 * D.card ≤ ∑ b, loss A i j D i b) :
    ∀ a, 0 < ∑ b, Q (cut A i j D) a b * x b := by
  classical
  intro a
  rw [row_cut A i j D hD x a]
  by_cases ha : a = i
  · subst a
    simp only [if_true]
    have hn : 2 * (D.card : ℚ) ≤ ∑ b, (loss A i j D i b : ℚ) := by
      exact_mod_cast paid
    have hb : 2 * (D.card : ℚ) * x j ≤ ∑ b, (loss A i j D i b : ℚ) * x b := calc
      _ ≤ (∑ b, (loss A i j D i b : ℚ)) * x j :=
        mul_le_mul_of_nonneg_right hn (hx j).le
      _ = ∑ b, (loss A i j D i b : ℚ) * x j := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (light b) (Nat.cast_nonneg _)
    linarith only [strict i, hb]
  · simp only [if_neg ha, sub_zero]
    exact add_pos_of_pos_of_nonneg (strict a) (Finset.sum_nonneg fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx b).le)

end JointMask
```
