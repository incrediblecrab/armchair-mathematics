```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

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
      _ = _ := Equiv.sum_comp (Equiv.mulRight τ) (f v)
  have he (σ : Equiv.Perm X) : (∑ z ∈ Finset.univ.erase u, f z σ) = D := by
    have hzero : f u σ = 0 := by simp [f]
    calc
      _ = ∑ z : X, f z σ := by
        simpa only [hzero, add_zero] using
          Finset.sum_erase_add Finset.univ (fun z => f z σ) (Finset.mem_univ u)
      _ = ∑ y : X, if H.Adj (σ u) y then (1 : ℕ) else 0 :=
        Equiv.sum_comp σ (fun y => if H.Adj (σ u) y then (1 : ℕ) else 0)
      _ = D := hD (σ u)
  calc
    _ = ∑ z ∈ Finset.univ.erase u, ∑ σ : Equiv.Perm X, f z σ := by
      rw [Finset.sum_congr rfl (fun z hz => hconst z (Finset.mem_erase.mp hz).1)]
      simp [f]
    _ = ∑ σ : Equiv.Perm X, ∑ z ∈ Finset.univ.erase u, f z σ := Finset.sum_comm
    _ = _ := by simp [he]

-- With W the opposite-color codegree, this counts mixed triangles, including
-- the correction for distinct incidence edges which share a projected endpoint.
theorem perm_weighted_edges {X T : Type*} [Fintype X] [Fintype T]
    (H : SimpleGraph X) (D : ℕ)
    (hD : ∀ x, (∑ y, if H.Adj x y then (1 : ℕ) else 0) = D)
    (u v : T → X) (W : T → ℕ) :
    (Fintype.card X - 1) *
        (∑ σ : Equiv.Perm X, ∑ t : T, if H.Adj (σ (u t)) (σ (v t)) then W t else 0) =
      (Fintype.card (Equiv.Perm X) * D) * ∑ t : T, if u t = v t then 0 else W t := by
  classical
  calc
    _ = ∑ t : T, (Fintype.card X - 1) *
        ∑ σ : Equiv.Perm X, if H.Adj (σ (u t)) (σ (v t)) then W t else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = ∑ t : T, (Fintype.card (Equiv.Perm X) * D) *
        (if u t = v t then 0 else W t) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : u t = v t
      · simp [h]
      · have hw (σ : Equiv.Perm X) :
            (if H.Adj (σ (u t)) (σ (v t)) then W t else 0) =
              (if H.Adj (σ (u t)) (σ (v t)) then (1 : ℕ) else 0) * W t := by
          by_cases he : H.Adj (σ (u t)) (σ (v t)) <;> simp [he]
        simp only [if_neg h, hw, ← Finset.sum_mul, ← Nat.mul_assoc,
          perm_edge_marginal H D hD (u t) (v t) h]
    _ = _ := (Finset.mul_sum ..).symm

end RectangleOverlay
```
