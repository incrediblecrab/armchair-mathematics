```lean
open Filter Topology in
theorem invariant_of_pinned_defect_in_proper_relation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (R : Submodule ℂ (H × H))
    (hR : IsClosed (R : Set (H × H))) (hproper : R ≠ ⊤)
    (hdiag : ∀ p ∈ R, (T p.1, T p.2) ∈ R)
    (u x : H) (hu : u ≠ 0) (hux : (u, x) ∈ R)
    (b v : ℕ → H) (hbv : ∀ n, (b n, v n) ∈ R)
    (hb : Tendsto b atTop (𝓝 0))
    (a : H) (C δ : ℝ) (hv : ∀ n, ‖v n‖ ≤ C)
    (hδ : 0 < δ) (ha : ∀ n, δ ≤ ‖inner ℂ a (v n)‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ y ∈ M, T y ∈ M := by
  classical
  let S : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun n => inner ℂ z (v n)) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := by
        intro y z hy hz
        have hy' : Tendsto (fun n => inner ℂ y (v n)) atTop (𝓝 0) := hy
        have hz' : Tendsto (fun n => inner ℂ z (v n)) atTop (𝓝 0) := hz
        simpa only [Set.mem_setOf_eq, inner_add_left, add_zero] using hy'.add hz'
      smul_mem' := by
        intro c z hz
        have hz' : Tendsto (fun n => inner ℂ z (v n)) atTop (𝓝 0) := hz
        simpa only [Set.mem_setOf_eq, inner_smul_left, mul_zero] using
          (tendsto_const_nhds (x := (starRingEnd ℂ) c)).mul hz' }
  have hfar : (S : Set H) ⊆ {z : H | δ ≤ ‖a - z‖ * C} := by
    intro z hz
    have hz' : Tendsto (fun n => inner ℂ z (v n)) atTop (𝓝 0) := hz
    have ht : Tendsto (fun n => ‖a - z‖ * C + ‖inner ℂ z (v n)‖)
        atTop (𝓝 (‖a - z‖ * C)) := by
      simpa only [norm_zero, add_zero] using
        (tendsto_const_nhds (x := ‖a - z‖ * C)).add hz'.norm
    apply ge_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro n
    calc
      δ ≤ ‖inner ℂ a (v n)‖ := ha n
      _ = ‖inner ℂ (a - z) (v n) + inner ℂ z (v n)‖ := by
        rw [inner_sub_left, sub_add_cancel]
      _ ≤ ‖inner ℂ (a - z) (v n)‖ + ‖inner ℂ z (v n)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))) le_rfl
  have haS : a ∉ S.topologicalClosure := by
    intro hm
    have hc : IsClosed {z : H | δ ≤ ‖a - z‖ * C} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : δ ≤ ‖a - a‖ * C := closure_minimal hfar hc hm
    exact hδ.not_ge (by simpa using hh)
  obtain ⟨l, hla, hl⟩ :=
    normalized_annihilator_of_notMem S.topologicalClosure isClosed_closure a haS
  let w := (InnerProductSpace.toDual ℂ H).symm l
  have hwrep (t : H) : inner ℂ w t = l t :=
    DFunLike.congr_fun ((InnerProductSpace.toDual ℂ H).apply_symm_apply l) t
  have hw : w ≠ 0 := by
    intro he
    have hh := (hwrep a).trans hla
    simpa [he] using hh
  -- Extract an actual vertical vector without assuming norm convergence of v.
  have hRw : ((0 : H), w) ∈ R := by
    by_contra hn
    obtain ⟨F, hFw, hF⟩ := normalized_annihilator_of_notMem R hR (0, w) hn
    let g := F.comp (ContinuousLinearMap.inr ℂ H H)
    let z := (InnerProductSpace.toDual ℂ H).symm g
    have hgz (t : H) : inner ℂ z t = F (0, t) :=
      DFunLike.congr_fun ((InnerProductSpace.toDual ℂ H).apply_symm_apply g) t
    have he (n : ℕ) : inner ℂ z (v n) = -F (b n, 0) := by
      have hh := congrArg F
        (show ((0 : H), v n) + (b n, 0) = (b n, v n) by ext <;> simp)
      rw [map_add, show F (b n, v n) = 0 from hF (hbv n)] at hh
      rw [hgz]
      linear_combination hh
    have hzS : z ∈ S := by
      let f := F.comp (ContinuousLinearMap.inl ℂ H H)
      have ht : Tendsto (fun n => f (b n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, map_zero] using (f.continuous.tendsto 0).comp hb
      change Tendsto (fun n => inner ℂ z (v n)) atTop (𝓝 0)
      simpa only [he, neg_zero] using
        (show Tendsto (fun n => -F (b n, 0)) atTop (𝓝 (-(0 : ℂ))) from ht.neg)
    have hlz : l z = 0 := hl (show z ∈ S.topologicalClosure from subset_closure hzS)
    have hz0 : inner ℂ z w = 0 := by
      apply norm_eq_zero.mp
      rw [norm_inner_symm, hwrep, hlz, norm_zero]
    exact one_ne_zero (hFw.symm.trans ((hgz w).symm.trans hz0))
  by_contra hn
  have hall := (no_invariant_iff_all_nonzero_cyclic T).mp hn
  have hfull (L : H →L[ℂ] (H × H))
      (hL : ∀ t, L (T t) = (T (L t).1, T (L t).2))
      (s : H) (hs : s ≠ 0) (hLs : L s ∈ R) : ∀ y : H, L y ∈ R := by
    have hle : orbitClosure T s ≤ R.comap L.toLinearMap := by
      apply orbitClosure_le_of_invariant
      · exact hR.preimage L.continuous
      · intro t ht
        change L (T t) ∈ R
        rw [hL]
        exact hdiag (L t) ht
      · exact hLs
    rw [hall s hs] at hle
    exact fun y => hle (show y ∈ (⊤ : Submodule ℂ H) from trivial)
  have hvert : ∀ t : H, ((0 : H), t) ∈ R :=
    hfull (ContinuousLinearMap.inr ℂ H H) (fun t => by
      change ((0 : H), T t) = (T 0, T t)
      rw [map_zero]) w hw hRw
  have hRu := R.sub_mem hux (hvert x)
  rw [show (u, x) - ((0 : H), x) = (u, 0) by ext <;> simp] at hRu
  have hhor : ∀ t : H, (t, (0 : H)) ∈ R :=
    hfull (ContinuousLinearMap.inl ℂ H H) (fun t => by
      change (T t, (0 : H)) = (T t, T 0)
      rw [map_zero]) u hu hRu
  apply hproper
  refine le_antisymm le_top ?_
  rintro ⟨s, t⟩ _
  rw [← show (s, (0 : H)) + (0, t) = (s, t) by ext <;> simp]
  exact R.add_mem (hhor s) (hvert t)
```
