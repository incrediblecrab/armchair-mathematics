```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

noncomputable def wedges {E : Type*} [Fintype E] (G : SimpleGraph E) (u v : E) : ℕ :=
  ∑ x : E, if G.Adj x u ∧ G.Adj x v then 1 else 0

noncomputable def closedWedges {E : Type*} [Fintype E] (G H : SimpleGraph E) : ℕ :=
  ∑ t : E × E, if H.Adj t.1 t.2 then wedges G t.1 t.2 else 0

theorem wedge_mass {E : Type*} [Fintype E] (G : SimpleGraph E) (d : ℕ)
    (hd : ∀ x, (∑ y, if G.Adj x y then (1 : ℕ) else 0) = d) :
    (∑ t : E × E, wedges G t.1 t.2) = Fintype.card E * d^2 := by
  classical
  have hx (x : E) :
      (∑ t : E × E, if G.Adj x t.1 ∧ G.Adj x t.2 then (1 : ℕ) else 0) = d^2 := by
    rw [Fintype.sum_prod_type, sq, ← hd x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : G.Adj x u <;> simp [h]
  unfold wedges
  rw [Finset.sum_comm]
  simp [hx]

-- No joint distributional assumption on two different closing edges.
theorem closedWedges_average {E Ω : Type*} [Fintype E] [Fintype Ω]
    (G : SimpleGraph E) (H : Ω → SimpleGraph E) (d M L : ℕ)
    (hd : ∀ x, (∑ y, if G.Adj x y then (1 : ℕ) else 0) = d)
    (hm : ∀ x y, M * (∑ w, if (H w).Adj x y then (1 : ℕ) else 0) ≤
      L * Fintype.card Ω) :
    M * (∑ w, closedWedges G (H w)) ≤ L * Fintype.card Ω * (Fintype.card E * d^2) := by
  classical
  unfold closedWedges
  rw [Finset.sum_comm, Finset.mul_sum, ← wedge_mass G d hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have h (w : Ω) : (if (H w).Adj t.1 t.2 then wedges G t.1 t.2 else 0) =
      (if (H w).Adj t.1 t.2 then 1 else 0) * wedges G t.1 t.2 := by
    by_cases he : (H w).Adj t.1 t.2 <;> simp [he]
  simp only [h, ← Finset.sum_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hm t.1 t.2)

-- The uniform regular host law is invariant under independent endpoint
-- relabelings. For either color the closing marginal has M=m-1 and L=D.
theorem two_color_average {E Ω Ψ : Type*} [Fintype E] [Fintype Ω] [Fintype Ψ]
    (R : Ω → SimpleGraph E) (B : Ψ → SimpleGraph E) (d M L : ℕ)
    (hr : ∀ w x, (∑ y, if (R w).Adj x y then (1 : ℕ) else 0) = d)
    (hb : ∀ v x, (∑ y, if (B v).Adj x y then (1 : ℕ) else 0) = d)
    (mr : ∀ x y, M * (∑ w, if (R w).Adj x y then (1 : ℕ) else 0) ≤ L * Fintype.card Ω)
    (mb : ∀ x y, M * (∑ v, if (B v).Adj x y then (1 : ℕ) else 0) ≤ L * Fintype.card Ψ) :
    M * (∑ w, ∑ v, (closedWedges (R w) (B v) + closedWedges (B v) (R w))) ≤
      2 * L * Fintype.card Ω * Fintype.card Ψ * (Fintype.card E * d^2) := by
  classical
  have h₁ :
      M * (∑ w, ∑ v, closedWedges (R w) (B v)) ≤
        Fintype.card Ω * (L * Fintype.card Ψ * (Fintype.card E * d^2)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun w _ => closedWedges_average (R w) B d M L (hr w) mb)).trans_eq
      (by simp)
  have h₂ :
      M * (∑ w, ∑ v, closedWedges (B v) (R w)) ≤
        Fintype.card Ψ * (L * Fintype.card Ω * (Fintype.card E * d^2)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum (fun v _ => closedWedges_average (B v) R d M L (hb v) mr)).trans_eq
      (by simp)
  simp only [Finset.sum_add_distrib, Nat.mul_add]
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

end RectangleOverlay
```
