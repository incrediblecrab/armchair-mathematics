```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

private theorem separable_sum {X Z R : Type*} [Fintype X] [Fintype Z] [Semiring R]
    (f : X → R) (g : Z → R) :
    (∑ t : X × Z, f t.1 * g t.2) = (∑ x, f x) * ∑ z, g z := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cross_energy {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (A : X → Y → ℝ) (B : Z → Y → ℝ) :
    (∑ t : X × Z, (∑ y, A t.1 y * B t.2 y)^2) =
      ∑ s : Y × Y, (∑ x, A x s.1 * A x s.2) * ∑ z, B z s.1 * B z s.2 := by
  calc
    _ = ∑ t : X × Z, ∑ s : Y × Y,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (sq _).trans (separable_sum (fun y => A t.1 y * B t.2 y)
        (fun y => A t.1 y * B t.2 y)).symm
    _ = ∑ s : Y × Y, ∑ t : X × Z,
        (A t.1 s.1 * B t.2 s.1) * (A t.1 s.2 * B t.2 s.2) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← separable_sum (fun x => A x s.1 * A x s.2) (fun z => B z s.1 * B z s.2)]
      apply Finset.sum_congr rfl
      intro t _
      ring

-- The two indexed families can, in particular, be all open neighborhoods
-- of the two triangle-free factors. No randomness or expansion of B is needed.
theorem rectangle_capacity {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    (L : I → E → Prop) (R : J → E → Prop) (a b k : ℕ)
    (hL : ∀ e, (∑ i, if L i e then (1 : ℕ) else 0) = a)
    (hR : ∀ e, (∑ j, if R j e then (1 : ℕ) else 0) = b)
    (hk : ∀ i j, (∑ e, if L i e ∧ R j e then (1 : ℕ) else 0) ≤ k) :
    Fintype.card E * (a*b) ≤ Fintype.card I * Fintype.card J * k := by
  classical
  have he (e : E) :
      (∑ t : I × J, if L t.1 e ∧ R t.2 e then (1 : ℕ) else 0) = a*b := by
    rw [← hL e, ← hR e, ← separable_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : L t.1 e <;> simp [h]
  calc
    _ = ∑ e : E, ∑ t : I × J, if L t.1 e ∧ R t.2 e then (1 : ℕ) else 0 := by
      simp [he]
    _ = ∑ t : I × J, ∑ e : E, if L t.1 e ∧ R t.2 e then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _t : I × J, k := Finset.sum_le_sum (fun t _ => hk t.1 t.2)
    _ = _ := by simp

-- Marginal needed for random relabelings: the ordered edge probability
-- is exactly D/(m-1), even when the bipartite incidence host is fixed.
theorem perm_edge_marginal {X : Type*} [Fintype X] (H : SimpleGraph X) (D : ℕ)
    (hD : ∀ x, (∑ y, if H.Adj x y then (1 : ℕ) else 0) = D)
    (u v : X) (hne : u ≠ v) :
    (Fintype.card X - 1) *
        (∑ σ : Equiv.Perm X, if H.Adj (σ u) (σ v) then (1 : ℕ) else 0) =
      Fintype.card (Equiv.Perm X) * D := by
  classical
  let f (z : X) (σ : Equiv.Perm X) := if H.Adj (σ u) (σ z) then (1 : ℕ) else 0
  have hconst (z : X) (hz : z ≠ u) :
      (∑ σ : Equiv.Perm X, f z σ) = ∑ σ : Equiv.Perm X, f v σ := by
    let τ := Equiv.swap v z
    have hu : τ u = u := Equiv.swap_apply_of_ne_of_ne hne (Ne.symm hz)
    have hv : τ v = z := Equiv.swap_apply_left v z
    have ht (σ : Equiv.Perm X) : f v (σ * τ) = f z σ := by
      change (if H.Adj (σ (τ u)) (σ (τ v)) then (1 : ℕ) else 0) = _
      rw [hu, hv]
    calc
      _ = ∑ σ : Equiv.Perm X, f v (σ * τ) :=
        Finset.sum_congr rfl (fun σ _ => (ht σ).symm)
      _ = _ := (Equiv.mulRight τ).sum_comp (f v)
  have he (σ : Equiv.Perm X) : (∑ z ∈ Finset.univ.erase u, f z σ) = D := by
    have hzero : f u σ = 0 := by simp [f]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), hzero, add_zero] at *
    exact ((σ.sum_comp (fun y => if H.Adj (σ u) y then (1 : ℕ) else 0))).trans (hD (σ u))
  calc
    _ = ∑ z ∈ Finset.univ.erase u, ∑ σ : Equiv.Perm X, f z σ := by
      rw [Finset.sum_congr rfl (fun z hz => hconst z (Finset.mem_erase.mp hz).1)]
      simp [f]
    _ = ∑ σ : Equiv.Perm X, ∑ z ∈ Finset.univ.erase u, f z σ := Finset.sum_comm
    _ = _ := by simp [he]

end RectangleOverlay
```
