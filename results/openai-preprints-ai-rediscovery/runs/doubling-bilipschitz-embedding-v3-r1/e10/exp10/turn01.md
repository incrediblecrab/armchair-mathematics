```lean
namespace EscapeFilter

variable {X C K : Type*}

noncomputable def cut (h : ℝ) (q : X → X → ℝ) (B : Set X) (x : X) : ℝ :=
  sInf (insert h ((fun z => q x z) '' B))

theorem cut_lower {h v : ℝ} {q : X → X → ℝ} {B : Set X} {x : X}
    (hv : v ≤ h) (hz : ∀ z ∈ B, v ≤ q x z) : v ≤ cut h q B x := by
  apply le_csInf ⟨h, Set.mem_insert _ _⟩
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, hB, rfl⟩
  · exact hv
  · exact hz z hB

theorem cut_upper {h : ℝ} {q : X → X → ℝ} (hh : 0 ≤ h)
    (hq : ∀ x z, 0 ≤ q x z) (B : Set X) (x : X) :
    cut h q B x ≤ h ∧ ∀ z ∈ B, cut h q B x ≤ q x z := by
  have hb : BddBelow (insert h ((fun z => q x z) '' B)) := by
    refine ⟨0, ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, _, rfl⟩
    · exact hh
    · exact hq x z
  exact ⟨csInf_le hb (Set.mem_insert _ _),
    fun z hz => csInf_le hb (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)⟩

theorem colored_cut [PseudoMetricSpace X] (h : ℝ) (hh : 0 < h)
    (q : X → X → ℝ) (hq : ∀ x z, 0 ≤ q x z) (hself : ∀ x, q x x = 0)
    (hsym : ∀ x y, q x y = q y x)
    (htri : ∀ x y z, q x z ≤ q x y + q y z)
    (E : X → ℝ) (hcap : ∀ x, E x ≤ h)
    (hesc : ∀ x z, h / 8 ≤ dist x z → E x ≤ q x z)
    (site : C → X) (col : C → K)
    (hnet : ∀ x, ∃ c, dist x (site c) ≤ h / 8)
    (hsep : ∀ c c', c ≠ c' → col c = col c' → 3*h ≤ dist (site c) (site c')) :
    ∃ G : K → X → ℝ,
      (∀ k x y, |G k x - G k y| ≤ h ∧ |G k x - G k y| ≤ q x y) ∧
      ∀ x y, h ≤ dist x y → dist x y < 2*h →
        ∃ k, max (E x) (E y) ≤ |G k x - G k y| := by
  let B (k : K) : Set X := {z | ∀ c, col c = k → h/4 ≤ dist z (site c)}
  let G (k : K) (x : X) := cut h q (B k) x
  have lo (k : K) (x : X) : 0 ≤ G k x := cut_lower hh.le (fun z _ => hq x z)
  have hi (k : K) (x : X) := cut_upper hh.le hq (B k) x
  have delta (k : K) (x y : X) : G k x - q x y ≤ G k y := by
    apply cut_lower
    · change G k x - q x y ≤ h
      have H : G k x ≤ h := (hi k x).1
      linarith [hq x y]
    · intro z hz
      have H : G k x ≤ q x z := (hi k x).2 z hz
      linarith [htri x y z]
  have detect (x y : X) (L : h ≤ dist x y) (U : dist x y < 2*h) :
      ∃ k, E x ≤ |G k x - G k y| := by
    obtain ⟨c, hc⟩ := hnet x
    have hy : y ∈ B (col c) := by
      intro c' hc'
      by_cases he : c' = c
      · subst c'
        have T := dist_triangle x (site c) y
        rw [dist_comm (site c) y] at T
        linarith
      · have A := dist_triangle (site c) x (site c')
        rw [dist_comm (site c) x] at A
        linarith [dist_triangle x y (site c'), hsep c c' (Ne.symm he) hc'.symm]
    have zero : G (col c) y = 0 := by
      apply le_antisymm _ (lo _ _)
      exact ((hi (col c) y).2 y hy).trans (hself y).le
    have lower : E x ≤ G (col c) x := by
      apply cut_lower (hcap x)
      intro z hz
      apply hesc
      have Z : h/4 ≤ dist z (site c) := hz c rfl
      have T := dist_triangle z x (site c)
      rw [dist_comm z x] at T
      linarith
    refine ⟨col c, ?_⟩
    rw [zero, sub_zero, abs_of_nonneg (lo _ _)]
    exact lower
  refine ⟨G, ?_, ?_⟩
  · intro k x y
    have Hx : G k x ≤ h := (hi k x).1
    have Hy : G k y ≤ h := (hi k y).1
    have A := delta k x y
    have D := delta k y x
    rw [hsym y x] at D
    exact ⟨abs_le.mpr ⟨by linarith [lo k x], by linarith [lo k y]⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro x y L U
    rcases le_total (E y) (E x) with H | H
    · simpa only [max_eq_left H] using detect x y L U
    · rw [dist_comm x y] at L U
      simpa only [max_eq_right H, abs_sub_comm (G _ y) (G _ x)] using detect y x L U

end EscapeFilter
```
