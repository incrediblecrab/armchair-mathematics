```lean
namespace ClusterGluing

def AtDistortion (F : Set RealL2) (n : ℕ) (D : ℝ) : Prop :=
  ∃ f : F → EuclideanSpace ℝ (Fin n), ∀ x y : F,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

theorem euclidean_pad {k n : ℕ} (h : k ≤ n) :
    ∃ p : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n), Isometry p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  let p (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + m)) :=
    WithLp.toLp 2 (Fin.addCases (fun i : Fin k => x i) (fun _ : Fin m => (0 : ℝ)))
  refine ⟨p, Isometry.of_dist_eq (fun x y => ?_)⟩
  simp only [EuclideanSpace.dist_eq]
  rw [Fin.sum_univ_add]
  simp [p]

theorem normalized_restriction {F S : Set RealL2} {k n : ℕ} (hkn : k ≤ n)
    (g : F → S) {s : ℝ} (hs : 0 < s) (hg : ∀ x y, dist (g x) (g y) = s * dist x y)
    (f : S → EuclideanSpace ℝ (Fin k)) {a D E : ℝ} (ha : 0 < a) (hDE : D ≤ E)
    (hf : ∀ x y, a * dist x y ≤ dist (f x) (f y) ∧
                  dist (f x) (f y) ≤ D * a * dist x y) :
    AtDistortion F n E := by
  obtain ⟨p, hp⟩ := euclidean_pad hkn
  let c := (a * s)⁻¹
  have hpos := mul_pos ha hs
  have hc : 0 < c := inv_pos.mpr hpos
  refine ⟨fun x => c • p (f (g x)), ?_⟩
  intro x y
  have scale (u v : EuclideanSpace ℝ (Fin n)) :
      dist (c • u) (c • v) = c * dist u v := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [scale, hp.dist_eq]
  obtain ⟨hlo, hup⟩ := hf (g x) (g y)
  rw [hg] at hlo hup
  dsimp only [c]
  rw [← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hlo]
  · apply (div_le_iff₀ hpos).mpr
    calc
      _ ≤ D * dist x y * (a * s) := by linarith only [hup]
      _ ≤ E * dist x y * (a * s) := by gcongr

end ClusterGluing
```
