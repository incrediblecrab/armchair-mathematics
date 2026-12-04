```lean
namespace SplitEulerAll

def lineIntegral (S : Finset ℂ) (a : ℤ) (F : ℂ → ℤ) : ℤ :=
  a + ∑ x ∈ S, (F x - a)

def flipAt (c : ℂ) : ℂ ↪ ℂ :=
  ⟨fun x => c - x, by intro x y h; change c - x = c - y at h; linear_combination -h⟩

noncomputable def breaksAt (S T : Finset ℂ) (c : ℂ) : Finset ℂ := by
  classical
  exact S ∪ T.map (flipAt c)

theorem all_convolution (S T : Finset ℂ) (a b : ℤ) (F G : ℂ → ℤ)
    (hF : ∀ x, x ∉ S → F x = a) (hG : ∀ x, x ∉ T → G x = b) (c : ℂ) :
    lineIntegral (breaksAt S T c) (a*b) (fun x => F x * G (c-x)) =
      a*b + (lineIntegral S a F - a)*b + a*(lineIntegral T b G - b) +
        ∑ x ∈ S, (F x - a)*(G (c-x) - b) := by
  classical
  let R := T.map (flipAt c)
  let U := breaksAt S T c
  let dF := fun x => F x - a
  let dG := fun y => G y - b
  have hSU : S ⊆ U := Finset.subset_union_left
  have hRU : R ⊆ U := Finset.subset_union_right
  have hout (x : ℂ) (hx : x ∉ R) : G (c-x) = b := by
    apply hG
    intro hy
    apply hx
    refine Finset.mem_map.mpr ⟨c-x, hy, ?_⟩
    change c - (c-x) = x
    ring
  have h₁ : (∑ x ∈ U, dF x) = ∑ x ∈ S, dF x :=
    (Finset.sum_subset hSU (fun x _ hx => by simp [dF, hF x hx])).symm
  have h₂ : (∑ x ∈ U, dG (c-x)) = ∑ y ∈ T, dG y := by
    calc
      _ = ∑ x ∈ R, dG (c-x) :=
        (Finset.sum_subset hRU (fun x _ hx => by simp [dG, hout x hx])).symm
      _ = ∑ y ∈ T, dG y := by
        dsimp only [R]
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro y _
        change dG (c - (c-y)) = dG y
        rw [show c - (c-y) = y by ring]
  have h₃ : (∑ x ∈ U, dF x * dG (c-x)) = ∑ x ∈ S, dF x * dG (c-x) :=
    (Finset.sum_subset hSU (fun x _ hx => by simp [dF, hF x hx])).symm
  have hterm (x : ℂ) : F x * G (c-x) - a*b =
      dF x * b + a * dG (c-x) + dF x * dG (c-x) := by
    dsimp [dF, dG]
    ring
  change a*b + (∑ x ∈ U, (F x * G (c-x) - a*b)) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    h₁, h₂, h₃]
  unfold lineIntegral
  dsimp only [dF, dG]
  ring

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

private theorem unique_sum (S T : Finset ℂ) (hS : S.Nonempty) (hT : T.Nonempty) :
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

theorem one_factor_identically_one (S T : Finset ℂ) (a b : ℤ) (F G : ℂ → ℤ)
    (hS : ∀ x, x ∈ S ↔ F x ≠ a) (hT : ∀ y, y ∈ T ↔ G y ≠ b)
    (hf : lineIntegral S a F = 1) (hg : lineIntegral T b G = 1)
    (hcyl : ∀ c, lineIntegral (breaksAt S T c) (a*b) (fun x => F x * G (c-x)) = 1) :
    (∀ x, F x = 1) ∨ (∀ y, G y = 1) := by
  classical
  have hF (x : ℂ) (hx : x ∉ S) : F x = a := by
    by_contra hn
    exact hx ((hS x).mpr hn)
  have hG (x : ℂ) (hx : x ∉ T) : G x = b := by
    by_contra hn
    exact hx ((hT x).mpr hn)
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨s, hsm, t, htm, hu⟩ := unique_sum S T hs ht
      obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset
        ((S.product T).image (fun p => p.1 + p.2))
      let D (c : ℂ) := ∑ x ∈ S, (F x - a)*(G (c-x) - b)
      have hd0 : D d = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hn : d-x ∉ T := by
          intro hy
          exact hd (Finset.mem_image.mpr
            ⟨(x, d-x), Finset.mem_product.mpr ⟨hx, hy⟩, by dsimp; ring⟩)
        simp [hG _ hn]
      have hst : D (s+t) = (F s - a)*(G t - b) := by
        unfold D
        rw [Finset.sum_eq_single s]
        · rw [show s+t-s = t by ring]
        · intro x hx hxs
          have hn : s+t-x ∉ T := fun hy => hxs (hu x hx _ hy (by ring)).1
          simp [hG _ hn]
        · exact fun h => (h hsm).elim
      have hconst : D (s+t) = D d := by
        apply add_left_cancel
        exact (all_convolution S T a b F G hF hG (s+t)).symm.trans
          ((hcyl (s+t)).trans ((hcyl d).symm.trans (all_convolution S T a b F G hF hG d)))
      have hn := mul_ne_zero (sub_ne_zero.mpr ((hS s).mp hsm))
        (sub_ne_zero.mpr ((hT t).mp htm))
      exact False.elim (hn (hst.symm.trans (hconst.trans hd0)))
    · have he (y : ℂ) : G y = b := hG y (fun h => ht ⟨y, h⟩)
      have hb : b = 1 := by simpa [lineIntegral, he] using hg
      exact Or.inr fun y => (he y).trans hb
  · have he (x : ℂ) : F x = a := hF x (fun h => hs ⟨x, h⟩)
    have ha : a = 1 := by simpa [lineIntegral, he] using hf
    exact Or.inl fun x => (he x).trans ha

end SplitEulerAll
```
