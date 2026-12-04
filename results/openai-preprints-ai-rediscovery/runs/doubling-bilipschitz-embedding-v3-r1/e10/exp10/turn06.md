```lean
namespace EscapeChain

variable {X : Type*}

inductive Route (w : X → X → ℝ) : X → X → ℝ → Prop
  | edge (x y : X) : Route w x y (w x y)
  | join {x y z : X} {s t : ℝ} :
      Route w x y s → Route w y z t → Route w x z (s+t)

theorem walk_of_route {w : X → X → ℝ} {x y : X} {c : ℝ} (H : Route w x y c) :
    ∃ (m : ℕ) (v : ℕ → X), v 0 = x ∧ v m = y ∧
      (∑ i ∈ Finset.range m, w (v i) (v (i+1))) = c := by
  induction H with
  | edge x y =>
    exact ⟨1, fun i => if i = 0 then x else y, by simp, by simp, by simp⟩
  | @join x y z s t _ _ ih₁ ih₂ =>
    obtain ⟨m, u, u0, um, cu⟩ := ih₁
    obtain ⟨n, v, v0, vn, cv⟩ := ih₂
    let V (i : ℕ) := if i < m then u i else v (i-m)
    have L (i : ℕ) (hi : i ≤ m) : V i = u i := by
      rcases lt_or_eq_of_le hi with hi | rfl
      · simp [V, hi]
      · simp [V, v0, um]
    have R (i : ℕ) : V (m+i) = v i := by
      have hh : ¬m+i < m := by omega
      simp [V, hh]
    have cl : (∑ i ∈ Finset.range m, w (V i) (V (i+1))) = s := by
      rw [← cu]
      apply Finset.sum_congr rfl
      intro i hi
      have lt := Finset.mem_range.mp hi
      rw [L i lt.le, L (i+1) (by omega)]
    have cr (i : ℕ) : w (V (m+i)) (V ((m+i)+1)) = w (v i) (v (i+1)) := by
      change w (V (m+i)) (V (m+(i+1))) = _
      rw [R, R]
    exact ⟨m+n, V, (L 0 (Nat.zero_le _)).trans u0, (R n).trans vn,
      by rw [Finset.sum_range_add, cl]; simp only [cr, cv]⟩

theorem first_exit [PseudoMetricSpace X] {p h δ c : ℝ} (hp : 1 < p)
    (hh : 0 < h) (hδ : 0 ≤ δ) {x y : X}
    (path : Route (fun u v : X => dist u v ^ p) x y c)
    (cheap : c ≤ δ * h^p) (far : h/8 ≤ dist x y) :
    ∃ (j : ℕ) (v : ℕ → X), 0 < j ∧ v 0 = x ∧
      (∀ i < j, dist x (v i) < h/8) ∧
      h/8 ≤ dist x (v j) ∧ dist x (v j) < h/8 + δ^(1/p)*h ∧
      (∀ i < j, dist (v i) (v (i+1)) ≤ δ^(1/p)*h) ∧
      (∑ i ∈ Finset.range j, dist (v i) (v (i+1)) ^ p) ≤ δ*h^p ∧
      (∑ i ∈ Finset.range j, dist (v i) (v (i+1)) ^ p) ^ (1/p) ≤
        8 * δ^(1/p) * dist x (v j) := by
  classical
  obtain ⟨m, v, v0, vm, cv⟩ := walk_of_route path
  let hit (i : ℕ) := h/8 ≤ dist x (v i)
  have last : hit m := by simpa only [hit, vm] using far
  have ex : ∃ i, hit i := ⟨m, last⟩
  let j := Nat.find ex
  have hj : h/8 ≤ dist x (v j) := Nat.find_spec ex
  have jm : j ≤ m := Nat.find_min' ex last
  have before (i : ℕ) (hi : i < j) : dist x (v i) < h/8 :=
    lt_of_not_ge (Nat.find_min ex hi)
  have jp : 0 < j := by
    by_contra! bad
    have hz : j = 0 := by omega
    rw [hz, v0, dist_self] at hj
    linarith
  let cost (i : ℕ) := dist (v i) (v (i+1)) ^ p
  have pos (i : ℕ) : 0 ≤ cost i := Real.rpow_nonneg dist_nonneg _
  have cj : (∑ i ∈ Finset.range j, cost i) ≤ δ*h^p := calc
    _ ≤ ∑ i ∈ Finset.range m, cost i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono jm) (fun i _ _ => pos i)
    _ = c := cv
    _ ≤ _ := cheap
  have hp0 : 0 < p := by linarith
  have cancel : p*(1/p) = 1 := by field_simp [hp0.ne']
  have root {a : ℝ} (ha : 0 ≤ a) (H : a ≤ δ*h^p) : a^(1/p) ≤ δ^(1/p)*h := calc
    _ ≤ (δ*h^p)^(1/p) := Real.rpow_le_rpow ha H (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hδ (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le,
        cancel, Real.rpow_one]
  have edges (i : ℕ) (hi : i < j) : dist (v i) (v (i+1)) ≤ δ^(1/p)*h := by
    have H : cost i ≤ ∑ l ∈ Finset.range j, cost l :=
      Finset.single_le_sum (fun l _ => pos l) (Finset.mem_range.mpr hi)
    have D := root (pos i) (H.trans cj)
    simpa only [cost, ← Real.rpow_mul dist_nonneg, cancel, Real.rpow_one] using D
  have prev : j-1 < j := by omega
  have adj : j-1+1 = j := by omega
  have E := edges (j-1) prev
  rw [adj] at E
  refine ⟨j, v, jp, v0, before, hj, ?_, edges, cj, ?_⟩
  · linarith only [dist_triangle x (v (j-1)) (v j), before _ prev, E]
  · calc
      _ ≤ δ^(1/p)*h := root (Finset.sum_nonneg (fun i _ => pos i)) cj
      _ ≤ δ^(1/p)*(8 * dist x (v j)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hj]) (Real.rpow_nonneg hδ _)
      _ = _ := by ring

end EscapeChain
```
