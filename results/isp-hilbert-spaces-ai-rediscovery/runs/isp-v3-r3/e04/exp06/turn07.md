```lean
theorem cumulative_gap_saturation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : ℕ → Submodule ℂ H) (u r : H)
    (hann : ∀ n, ∀ w ∈ F n, inner ℂ r w = 0)
    (hfill : u - r ∈ closure (⋃ n, (F n : Set H))) :
    (∀ n, ∀ w ∈ F n, ‖u - w‖ ^ 2 = ‖r‖ ^ 2 + ‖(u - r) - w‖ ^ 2) ∧
    IsGLB {d : ℝ | ∃ n, ∃ w ∈ F n, ‖u - w‖ ^ 2 = d} (‖r‖ ^ 2) := by
  let f := (InnerProductSpace.toDual ℂ H) r
  have hs : (⋃ n, (F n : Set H)) ⊆ (LinearMap.ker f.toLinearMap : Set H) := by
    intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
    change f w = 0
    simpa only [f, InnerProductSpace.toDual_apply_apply] using hann n w hn
  have hfr : f (u - r) = 0 := closure_minimal hs f.isClosed_ker hfill
  have hr : inner ℂ r (u - r) = 0 := by
    simpa only [f, InnerProductSpace.toDual_apply_apply] using hfr
  have hid (n : ℕ) (w : H) (hw : w ∈ F n) :
      ‖u - w‖ ^ 2 = ‖r‖ ^ 2 + ‖(u - r) - w‖ ^ 2 := by
    let v := (u - r) - w
    have hv : inner ℂ r v = 0 := by simp [v, inner_sub_right, hr, hann n w hw]
    have hv' : inner ℂ v r = 0 := by rw [← inner_conj_symm, hv]; simp
    have he : inner ℂ (r + v) (r + v) = inner ℂ r r + inner ℂ v v := by
      simp [inner_add_left, inner_add_right, hv, hv']
    simp only [inner_self_eq_norm_sq_to_K] at he
    have he' : ‖r + v‖ ^ 2 = ‖r‖ ^ 2 + ‖v‖ ^ 2 := by exact_mod_cast he
    rwa [show r + v = u - w by dsimp [v]; abel] at he'
  refine ⟨hid, ?_, ?_⟩
  · rintro d ⟨n, w, hw, rfl⟩
    rw [hid n w hw]
    linarith [sq_nonneg ‖(u - r) - w‖]
  · intro b hb
    have hl : (⋃ n, (F n : Set H)) ⊆ {w : H | b ≤ ‖u - w‖ ^ 2} := by
      intro w hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw
      exact hb ⟨n, w, hn, rfl⟩
    have hc : IsClosed {w : H | b ≤ ‖u - w‖ ^ 2} :=
      isClosed_le continuous_const (by fun_prop)
    have h := closure_minimal hl hc hfill
    change b ≤ ‖u - (u - r)‖ ^ 2 at h
    simpa using h
```
