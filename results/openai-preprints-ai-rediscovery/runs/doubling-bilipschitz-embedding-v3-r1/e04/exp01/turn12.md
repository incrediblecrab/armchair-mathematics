```lean
theorem netGraph_l2_infinite : ¬ Module.Finite ℝ RealL2 := by
  classical
  let e (i : ℕ) : RealL2 := lp.single 2 i (1 : ℝ)
  let coord (i : ℕ) : RealL2 →+ ℝ :=
    { toFun := fun x => x i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have ind : LinearIndependent ℝ e := by
    apply linearIndependent_iff.mpr
    intro l hl
    ext i
    change l i = 0
    by_cases hi : i ∈ l.support
    · calc
        l i = coord i ((Finsupp.linearCombination ℝ e) l) := by
          rw [Finsupp.linearCombination_apply]
          change l i = coord i (∑ j ∈ l.support, l j • e j)
          rw [map_sum, Finset.sum_eq_single_of_mem i hi]
          · change l i = l i * ((lp.single 2 i (1 : ℝ) : RealL2) i)
            rw [lp.single_apply_self, mul_one]
          · intro j _ hji
            change l j * ((lp.single 2 j (1 : ℝ) : RealL2) i) = 0
            have hz := lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ) hji.symm
            exact (congrArg (fun x : ℝ => l j * x) hz).trans (mul_zero _)
        _ = 0 := by rw [hl, map_zero]
    · simpa only [Finsupp.mem_support_iff, not_not] using hi
  intro h
  have hf : Finite ℕ := ind.finite
  exact not_finite ℕ

theorem netGraph_fresh_axis (A : Finset RealL2) :
    ∃ n : RealL2, ‖n‖ = 1 ∧ ∀ u ∈ A, inner ℝ u n = 0 := by
  classical
  let K := Submodule.span ℝ (A : Set RealL2)
  letI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ A.finite_toSet
  have proper : K ≠ ⊤ := by
    intro ht
    apply netGraph_l2_infinite
    apply FiniteDimensional.of_surjective K.subtype
    intro x
    have hx : x ∈ K := by rw [ht]; exact Submodule.mem_top
    exact ⟨⟨x,hx⟩,rfl⟩
  letI : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have nonzero : Kᗮ ≠ ⊥ := fun h => proper (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · intro u hu
    have huK : u ∈ K := Submodule.subset_span (show u ∈ (A : Set RealL2) from hu)
    rw [real_inner_smul_right, (K.mem_orthogonal v).mp hv u huK, mul_zero]

theorem netGraph_private_frame {I : Type*} (A : Finset RealL2) (edges : Finset I) :
    ∃ d : I → RealL2,
      (∀ i ∈ edges, ‖d i‖ = 1 ∧ ∀ u ∈ A, inner ℝ u (d i) = 0) ∧
      ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → inner ℝ (d i) (d j) = 0 := by
  classical
  induction edges using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert e F he ih =>
    obtain ⟨d,hd,ho⟩ := ih
    obtain ⟨v,hv,hperp⟩ := netGraph_fresh_axis (A ∪ F.image d)
    have hF (i : I) (hi : i ∈ F) : inner ℝ (d i) v = 0 :=
      hperp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem d hi))
    let g (i : I) := if i = e then v else d i
    have ge : g e = v := by simp [g]
    have gi (i : I) (hi : i ∈ F) : g i = d i := by
      have hne : i ≠ e := fun h => he (h ▸ hi)
      simp [g,hne]
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with eq | hi'
      · rw [eq, ge]
        exact ⟨hv, fun u hu => hperp _ (Finset.mem_union_left _ hu)⟩
      · rw [gi i hi']
        exact hd i hi'
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with ei | fi
      · rcases Finset.mem_insert.mp hj with ej | fj
        · exact (hij (ei.trans ej.symm)).elim
        · rw [ei, ge, gi j fj, real_inner_comm]
          exact hF j fj
      · rcases Finset.mem_insert.mp hj with ej | fj
        · rw [ej, ge, gi i fi]
          exact hF i fi
        · rw [gi i fi, gi j fj]
          exact ho i fi j fj hij

theorem netGraph_realization_axes {I : Type*} (A : Finset RealL2) (edges : Finset I) :
    ∃ (H : RealL2) (d : I → RealL2),
      ‖H‖ = 1 ∧ (∀ u ∈ A, inner ℝ u H = 0) ∧
      (∀ i ∈ edges, ‖d i‖ = 1 ∧ inner ℝ H (d i) = 0 ∧
        ∀ u ∈ A, ∀ a : ℝ, inner ℝ (u + a • H) (d i) = 0) ∧
      ∀ i ∈ edges, ∀ j ∈ edges, i ≠ j → inner ℝ (d i) (d j) = 0 := by
  classical
  obtain ⟨H, hH, hA⟩ := netGraph_fresh_axis A
  obtain ⟨d, hd, hpair⟩ := netGraph_private_frame (insert H A) edges
  refine ⟨H, d, hH, hA, ?_, hpair⟩
  intro i hi
  obtain ⟨hn, ho⟩ := hd i hi
  have hHd := ho H (Finset.mem_insert_self _ _)
  refine ⟨hn, hHd, ?_⟩
  intro u hu a
  rw [inner_add_left, real_inner_smul_left, hHd,
    ho u (Finset.mem_insert_of_mem hu), mul_zero, add_zero]
```
