```lean
namespace SplitEulerRigidity

-- Maximize the real part, then maximize the imaginary part among ties.
private theorem extreme (S : Finset ℂ) (hS : S.Nonempty) :
    ∃ a ∈ S, ∀ x ∈ S, x.re ≤ a.re ∧ (x.re = a.re → x.im ≤ a.im) := by
  classical
  obtain ⟨u, hu, hmax⟩ := S.exists_max_image Complex.re hS
  let U := S.filter (fun x => x.re = u.re)
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨a, ha, him⟩ := U.exists_max_image Complex.im ⟨u, huU⟩
  obtain ⟨haS, har⟩ := Finset.mem_filter.mp ha
  refine ⟨a, haS, fun x hx => ⟨?_, ?_⟩⟩
  · rw [har]
    exact hmax x hx
  · intro he
    exact him x (Finset.mem_filter.mpr ⟨hx, he.trans har⟩)

theorem unique_extreme_sum (S T : Finset ℂ) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ s ∈ S, ∃ t ∈ T, ∀ x ∈ S, ∀ y ∈ T, x + y = s + t → x = s ∧ y = t := by
  obtain ⟨s, hs, hsmax⟩ := extreme S hS
  obtain ⟨t, ht, htmax⟩ := extreme T hT
  refine ⟨s, hs, t, ht, ?_⟩
  intro x hx y hy he
  obtain ⟨hxr, hxi⟩ := hsmax x hx
  obtain ⟨hyr, hyi⟩ := htmax y hy
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re] at hr
  simp only [Complex.add_im] at hi
  have exr : x.re = s.re := by linarith
  have eyr : y.re = t.re := by linarith
  have h₁ := hxi exr
  have h₂ := hyi eyr
  exact ⟨Complex.ext exr (by linarith), Complex.ext eyr (by linarith)⟩

-- A constant convolution of two finite Euler-defect functions forces one
-- defect to vanish identically, not merely its generic contribution.
theorem constant_defect_convolution (S T : Finset ℂ) (f g : ℂ → ℤ)
    (hf : ∀ x, x ∈ S ↔ f x ≠ 0) (hg : ∀ y, y ∈ T ↔ g y ≠ 0)
    (hconst : ∀ c d : ℂ, (∑ x ∈ S, f x * g (c - x)) =
      ∑ x ∈ S, f x * g (d - x)) :
    (∀ x, f x = 0) ∨ (∀ y, g y = 0) := by
  classical
  by_cases hS : S.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨s, hs, t, ht, hu⟩ := unique_extreme_sum S T hS hT
      obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset
        ((S.product T).image (fun p => p.1 + p.2))
      have hzero : (∑ x ∈ S, f x * g (d - x)) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have h : g (d - x) = 0 := by
          by_contra hn
          exact hd (Finset.mem_image.mpr
            ⟨(x, d - x), Finset.mem_product.mpr ⟨hx, (hg _).mpr hn⟩, by dsimp; ring⟩)
        rw [h, mul_zero]
      have hsingle : (∑ x ∈ S, f x * g (s + t - x)) = f s * g t := by
        rw [Finset.sum_eq_single s]
        · rw [show s + t - s = t by ring]
        · intro x hx hxs
          have h : g (s + t - x) = 0 := by
            by_contra hn
            exact hxs (hu x hx _ ((hg _).mpr hn) (by ring)).1
          rw [h, mul_zero]
        · exact fun h => (h hs).elim
      exact False.elim ((mul_ne_zero ((hf s).mp hs) ((hg t).mp ht))
        (hsingle.symm.trans ((hconst (s + t) d).trans hzero)))
    · right
      intro y
      by_contra hn
      exact hT ⟨y, (hg y).mpr hn⟩
  · left
    intro x
    by_contra hn
    exact hS ⟨x, (hf x).mpr hn⟩

end SplitEulerRigidity
```
