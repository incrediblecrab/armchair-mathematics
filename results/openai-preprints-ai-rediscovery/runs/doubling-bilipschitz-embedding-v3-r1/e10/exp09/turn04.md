```lean
namespace SpineGlue

noncomputable def height {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (π : S → E) (x : S) : ℝ := dist (x : E) (π x)

noncomputable def residual {E V I : Type*} [Sub V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (x : S) : V :=
  F (i x) x - F (i x) (π x)

private theorem four_vectors {V : Type*} [NormedAddCommGroup V] (a b c d : V) :
    dist (a-b) (c-d) ≤ dist a c + dist b d ∧
    dist a c ≤ dist (a-b) (c-d) + dist b d := by
  simp only [dist_eq_norm]
  constructor
  · calc
      _ = ‖(a-c) - (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_sub_le ..
  · calc
      _ = ‖((a-b)-(c-d)) + (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_add_le ..

theorem own_extension_bounds {E V I : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hext : ∀ j u v, dist (F j u) (F j v) ≤ D * dist u v)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y) :
    (∀ x y, height π x - height π y ≤ 2 * dist x y) ∧
    (∀ x y, dist x y ≤ height π x + dist (π x) (π y) + height π y) ∧
    (∀ x, ‖residual π i F x‖ ≤ D * height π x) ∧
    (∀ x y, i x = i y → dist x y ≤
      dist (residual π i F x) (residual π i F y) + D * dist (π x) (π y)) ∧
    (∀ x y, dist (residual π i F x) (residual π i F y) ≤ 2*D*C * dist x y) := by
  have size (x : S) : ‖residual π i F x‖ ≤ D * height π x := by
    simpa only [residual, height, dist_eq_norm] using hext (i x) (x : E) (π x)
  have same (x y : S) (he : i x = i y) :
      dist (residual π i F x) (residual π i F y) ≤
          dist (F (i x) x) (F (i x) y) + dist (F (i x) (π x)) (F (i x) (π y)) ∧
      dist (F (i x) x) (F (i x) y) ≤
          dist (residual π i F x) (residual π i F y) + dist (F (i x) (π x)) (F (i x) (π y)) := by
    simpa only [residual, ← he] using
      four_vectors (F (i x) x) (F (i x) (π x)) (F (i x) y) (F (i x) (π y))
  refine ⟨?_, ?_, size, ?_, ?_⟩
  · intro x y
    have H := dist_triangle (x : E) (y : E) (π x)
    have J := dist_triangle (y : E) (π y) (π x)
    rw [dist_comm (π y) (π x)] at J
    change dist (x : E) (π x) - dist (y : E) (π y) ≤ 2 * dist (x : E) (y : E)
    have K : dist (π x) (π y) ≤ dist (x : E) (y : E) := hp x y
    linarith
  · intro x y
    have H := dist_triangle (x : E) (π x) (y : E)
    have J := dist_triangle (π x) (π y) (y : E)
    rw [dist_comm (π y) (y : E)] at J
    change dist (x : E) (y : E) ≤ dist (x : E) (π x) + dist (π x) (π y) + dist (y : E) (π y)
    linarith
  · intro x y he
    exact (hchart x y he).trans (((same x y he).2).trans
      (add_le_add (le_refl _) (hext (i x) (π x) (π y))))
  · intro x y
    by_cases he : i x = i y
    · have H : dist (F (i x) (x : E)) (F (i x) (y : E)) ≤ D * dist x y :=
        hext (i x) x y
      have K := (hext (i x) (π x) (π y)).trans (mul_le_mul_of_nonneg_left (hp x y) hD)
      have J := mul_le_mul_of_nonneg_right hC (mul_nonneg hD (dist_nonneg : 0 ≤ dist x y))
      nlinarith only [(same x y he).1, H, K, J]
    · have H := hsep x y he
      have A := mul_le_mul_of_nonneg_left ((le_max_left ..).trans H) hD
      have B := mul_le_mul_of_nonneg_left ((le_max_right ..).trans H) hD
      have J : dist (residual π i F x) (residual π i F y) ≤
          ‖residual π i F x‖ + ‖residual π i F y‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le ..
      nlinarith only [A, B, J, size x, size y]

def blocks {X U V W : Type*} (s : X → U) (g : X → V) (h : X → ℝ)
    (u : X → W) (x : X) : U × V × ℝ × W := (s x, g x, h x, u x)

theorem blocks_lower {X U V W I : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace U] [PseudoMetricSpace V] [PseudoMetricSpace W]
    (i : X → I) (s : X → U) (g : X → V) (h : X → ℝ) (u : X → W)
    (D T : ℝ) (hD : 0 ≤ D) (hTD : D + 1 ≤ T) (hT8 : 8 ≤ T)
    (path : ∀ x y, dist x y ≤ h x + dist (s x) (s y) + h y)
    (same : ∀ x y, i x = i y → dist x y ≤ dist (g x) (g y) + D * dist (s x) (s y))
    (detect : ∀ x y, i x ≠ i y → h y ≤ h x → 0 < h x → h x ≤ 2 * h y →
      dist x y ≤ 4 * h x → dist x y ≤ T * dist (u x) (u y)) :
    ∀ x y, dist x y ≤ T * dist (blocks s g h u x) (blocks s g h u y) := by
  have ordered (x y : X) (hxy : h y ≤ h x) :
      dist x y ≤ T * dist (blocks s g h u x) (blocks s g h u y) := by
    let M := dist (blocks s g h u x) (blocks s g h u y)
    have hM : 0 ≤ M := dist_nonneg
    have eqM : M = max (dist (s x) (s y)) (max (dist (g x) (g y))
        (max (dist (h x) (h y)) (dist (u x) (u y)))) := rfl
    have S : dist (s x) (s y) ≤ M := by rw [eqM]; exact le_max_left ..
    have G : dist (g x) (g y) ≤ M := by rw [eqM]; exact (le_max_left ..).trans (le_max_right ..)
    have H : h x - h y ≤ M := by
      rw [eqM, Real.dist_eq]
      exact (le_abs_self _).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have B : dist (u x) (u y) ≤ M := by
      rw [eqM]
      exact (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
    change dist x y ≤ T * M
    by_cases he : i x = i y
    · nlinarith only [same x y he, G, mul_le_mul_of_nonneg_left S hD,
        mul_le_mul_of_nonneg_right hTD hM]
    have big := mul_le_mul_of_nonneg_right hT8 hM
    by_cases hp : dist x y ≤ 2 * dist (s x) (s y)
    · linarith only [S, hp, big, hM]
    have hd : dist x y ≤ 4 * h x := by linarith only [path x y, hp, hxy]
    have pos : 0 < h x := by linarith only [hp, hd, dist_nonneg (x := s x) (y := s y)]
    by_cases hc : h x ≤ 2 * h y
    · exact (detect x y he hxy pos hc hd).trans
        (mul_le_mul_of_nonneg_left B (by linarith only [hT8]))
    · linarith only [hc, hd, H, big]
  intro x y
  rcases le_total (h y) (h x) with H | H
  · exact ordered x y H
  · rw [dist_comm x y, dist_comm (blocks s g h u x) (blocks s g h u y)]
    exact ordered y x H

theorem glue_over_spine {E V I U W : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] [PseudoMetricSpace U] [PseudoMetricSpace W] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (s : S → U) (u : S → W)
    (C D K L T : ℝ) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hL : K ≤ L) (hL' : 2*D*C ≤ L) (hL2 : 2 ≤ L)
    (hTD : D + 1 ≤ T) (hT8 : 8 ≤ T)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hs : ∀ x y, dist (π x) (π y) ≤ dist (s x) (s y) ∧ dist (s x) (s y) ≤ K * dist x y)
    (hext : ∀ j v z, dist (F j v) (F j z) ≤ D * dist v z)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y)
    (hu : ∀ x y, dist (u x) (u y) ≤ dist x y)
    (detect : ∀ x y, i x ≠ i y → height π y ≤ height π x → 0 < height π x →
      height π x ≤ 2 * height π y → dist x y ≤ 4 * height π x →
      dist x y ≤ T * dist (u x) (u y)) :
    let f := blocks s (residual π i F) (height π) u
    ∀ x y, dist x y ≤ T * dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨hh, ht, _, hsame, hg⟩ := own_extension_bounds π i F C D hC hD hp hext hchart hsep
  have low := blocks_lower i s (residual π i F) (height π) u D T hD hTD hT8
    (fun x y => by linarith only [ht x y, (hs x y).1])
    (fun x y he => (hsame x y he).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hs x y).1 hD))) detect
  intro x y
  refine ⟨low x y, ?_⟩
  change max _ (max _ (max (dist (height π x) (height π y)) (dist (u x) (u y)))) ≤ _
  have dn : 0 ≤ dist x y := dist_nonneg
  have hrev := hh y x
  rw [dist_comm y x] at hrev
  refine max_le ((hs x y).2.trans (mul_le_mul_of_nonneg_right hL dn))
    (max_le ((hg x y).trans (mul_le_mul_of_nonneg_right hL' dn)) (max_le ?_ ?_))
  · rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith only [hrev], hh x y⟩).trans
      (mul_le_mul_of_nonneg_right hL2 dn)
  · calc
      _ ≤ dist x y := hu x y
      _ = 1 * dist x y := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hL2]) dn

end SpineGlue
```
