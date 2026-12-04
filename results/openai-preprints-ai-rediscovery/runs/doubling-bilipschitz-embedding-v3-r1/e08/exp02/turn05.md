```lean
-- q can be shortest-path cost with edge costs (dist u v)^2.
-- The clipped q-distance to B is zero on B and has squared-step increments.
private theorem route_cut_envelope {X : Type*} [PseudoMetricSpace X]
    (q : X → X → ℝ) (q0 : ∀ x, q x x = 0) (qp : ∀ x y, 0 ≤ q x y)
    (qd : ∀ x y z, q x z - q y z ≤ (dist x y)^2)
    (h : ℝ) (hh : 0 < h) (B : Finset X) :
    ∃ G : X → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ h) ∧
      (∀ x y, G x - G y ≤ (dist x y)^2 / h) ∧
      (∀ z ∈ B, G z = 0) ∧
      ∀ x t, t ≤ h → (∀ z ∈ B, t*h ≤ q x z) → t ≤ G x := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => h, fun _ => ⟨hh.le, le_rfl⟩, ?_, by simp, ?_⟩
    · intro x y
      rw [sub_self]
      positivity
    · intro x t ht _
      exact ht
  | insert c B hc ih =>
    obtain ⟨g, hb, hd, hz, hl⟩ := ih
    refine ⟨fun x => min (g x) (q x c / h), ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨le_min (hb x).1 (div_nonneg (qp x c) hh.le),
        (min_le_left ..).trans (hb x).2⟩
    · intro x y
      by_cases hy : g y ≤ q y c / h
      · rw [min_eq_left hy]
        linarith only [min_le_left (g x) (q x c / h), hd x y]
      · rw [min_eq_right (le_of_not_ge hy)]
        have H : q x c / h - q y c / h ≤ (dist x y)^2 / h := by
          rw [← sub_div]
          exact div_le_div_of_nonneg_right (qd x y c) hh.le
        linarith only [min_le_right (g x) (q x c / h), H]
    · intro z hzc
      rcases Finset.mem_insert.mp hzc with he | hmem
      · subst z
        rw [q0, zero_div, min_eq_right (hb c).1]
      · rw [hz z hmem, min_eq_left (div_nonneg (qp z c) hh.le)]
    · intro x t ht H
      exact le_min (hl x t ht (fun z hz' => H z (Finset.mem_insert_of_mem hz')))
        ((le_div_iff₀ hh).mpr (H c (Finset.mem_insert_self ..)))

-- A color cuts out the complement of the h/4-balls around its net sites.
-- Only escape from B(x,h/8) is charged; q need not be doubling.
theorem route_colored_escape {X I : Type*} [PseudoMetricSpace X] [Fintype X]
    (q : X → X → ℝ) (q0 : ∀ x, q x x = 0) (qp : ∀ x y, 0 ≤ q x y)
    (qd : ∀ x y z, q x z - q y z ≤ (dist x y)^2)
    (h : ℝ) (hh : 0 < h) (net : X → X) (color : X → I)
    (cover : ∀ x, dist x (net x) ≤ h/8)
    (sparse : ∀ u v, color (net u) = color (net v) →
      net u = net v ∨ 3*h ≤ dist (net u) (net v)) :
    ∃ G : I → X → ℝ,
      (∀ i x y, |G i x - G i y| ≤ h ∧ |G i x - G i y| ≤ (dist x y)^2/h) ∧
      ∀ x y e, h ≤ dist x y → dist x y < 2*h → e ≤ h →
        (∀ z, h/8 ≤ dist x z → e*h ≤ q x z) →
        e ≤ G (color (net x)) x - G (color (net x)) y := by
  classical
  let B (i : I) := Finset.univ.filter (fun z : X =>
    ∀ u : X, color (net u) = i → h/4 ≤ dist z (net u))
  choose G hb hd hz hl using fun i : I => route_cut_envelope q q0 qp qd h hh (B i)
  refine ⟨G, ?_, ?_⟩
  · intro i x y
    have H := hd i y x
    rw [dist_comm y x] at H
    constructor
    · apply abs_le.mpr
      constructor <;> linarith [(hb i x).1, (hb i x).2, (hb i y).1, (hb i y).2]
    · exact abs_le.mpr ⟨by linarith only [H], hd i x y⟩
  · intro x y e hxy hxy' he hescape
    have By : y ∈ B (color (net x)) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro u hu
      rcases sparse u x hu with heq | hs
      · rw [heq]
        have T := dist_triangle x (net x) y
        rw [dist_comm (net x) y] at T
        linarith only [T, cover x, hxy, hh]
      · have T := dist_triangle (net u) y x
        have U := dist_triangle (net u) x (net x)
        rw [dist_comm (net u) y, dist_comm y x] at T
        linarith only [T, U, hs, cover x, hxy', hh]
    rw [hz _ y By, sub_zero]
    apply hl _ x e he
    intro z hmem
    have H := (Finset.mem_filter.mp hmem).2 x rfl
    have T := dist_triangle z x (net x)
    rw [dist_comm z x] at T
    exact hescape z (by linarith only [H, T, cover x])
```
