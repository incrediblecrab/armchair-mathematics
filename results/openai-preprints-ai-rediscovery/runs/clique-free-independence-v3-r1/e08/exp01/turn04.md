```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

private theorem sum_over_fibers {E V R : Type*} [Fintype E] [Fintype V] [Semiring R]
    (p : E → V) (b : ℕ)
    (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b) (f : V → R) :
    (∑ e : E, f (p e)) = (b : R) * ∑ x : V, f x := by
  classical
  calc
    _ = ∑ e : E, ∑ x : V, if p e = x then f x else 0 := by simp
    _ = ∑ x : V, ∑ e : E, if p e = x then f x else 0 := Finset.sum_comm
    _ = ∑ x : V, (b : R) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, hb, nsmul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]

noncomputable def commonCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x y : V) : ℕ :=
  ∑ z : V, if H.Adj x z ∧ H.Adj y z then 1 else 0

noncomputable def fourWalks {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  ∑ t : V × V, (commonCount H t.1 t.2 : ℝ)^2

section Lift

variable {E V : Type*} [Fintype E] [Fintype V]
variable (p : E → V) (b : ℕ)
variable (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b)
variable (H : SimpleGraph V) (K : SimpleGraph E)
variable (hk : ∀ e f, K.Adj e f ↔ H.Adj (p e) (p f))

include hb hk

theorem commonCount_lift (x y : E) :
    commonCount K x y = b * commonCount H (p x) (p y) := by
  classical
  calc
    _ = ∑ z : E, if H.Adj (p x) (p z) ∧ H.Adj (p y) (p z) then (1 : ℕ) else 0 := by
      unfold commonCount
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : H.Adj (p x) (p z) ∧ H.Adj (p y) (p z)
      · have h' := And.intro ((hk x z).mpr h.1) ((hk y z).mpr h.2)
        simp [h, h']
      · have h' : ¬ (K.Adj x z ∧ K.Adj y z) :=
          fun u => h ⟨(hk x z).mp u.1, (hk y z).mp u.2⟩
        simp [h, h']
    _ = _ := by
      simpa [commonCount] using sum_over_fibers p b hb
        (fun z => if H.Adj (p x) z ∧ H.Adj (p y) z then (1 : ℕ) else 0)

theorem fourWalks_lift : fourWalks K = (b : ℝ)^4 * fourWalks H := by
  classical
  let f : V → V → ℝ := fun x y => (commonCount H x y : ℝ)^2
  have hinner (x : V) :
      (∑ e : E, f x (p e)) = (b : ℝ) * ∑ y : V, f x y :=
    sum_over_fibers p b hb (f x)
  have houter := sum_over_fibers p b hb (fun x => ∑ y : V, f x y)
  simp only [fourWalks, Fintype.sum_prod_type]
  calc
    _ = ∑ e : E, ∑ g : E, (b : ℝ)^2 * f (p e) (p g) := by
      simp only [f, commonCount_lift p b hb H K hk, Nat.cast_mul, mul_pow]
    _ = (b : ℝ)^2 * ((b : ℝ) * ((b : ℝ) * ∑ x : V, ∑ y : V, f x y)) := by
      simp_rw [← Finset.mul_sum, hinner, ← Finset.mul_sum, houter]
    _ = _ := by dsimp only [f]; ring

theorem mixed_wedges_sq_le (S : Finset (E × E)) :
    (∑ t ∈ S, (commonCount K t.1 t.2 : ℝ))^2 ≤
      (S.card : ℝ) * ((b : ℝ)^4 * fourWalks H) := by
  classical
  let f : E × E → ℝ := fun t => commonCount K t.1 t.2
  calc
    _ ≤ (S.card : ℝ) * ∑ t ∈ S, (f t)^2 := by
      simpa [f] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    _ ≤ (S.card : ℝ) * fourWalks K := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [fourWalks_lift p b hb H K hk]

end Lift

section Regular

variable {X : Type*} [Fintype X] (G : SimpleGraph X) (D : ℕ)
variable (hD : ∀ z : X, (∑ x : X, if G.Adj x z then (1 : ℕ) else 0) = D)

include hD

theorem total_wedges :
    (∑ t : X × X, commonCount G t.1 t.2) = Fintype.card X * D^2 := by
  classical
  have h (z : X) :
      (∑ t : X × X, if G.Adj t.1 z ∧ G.Adj t.2 z then (1 : ℕ) else 0) = D^2 := by
    rw [Fintype.sum_prod_type, sq, ← hD z, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : G.Adj x z <;> simp [hx]
  unfold commonCount
  rw [Finset.sum_comm]
  simp [h, nsmul_eq_mul]

theorem mixed_wedges_family {Ω : Type*} [Fintype Ω] (S : Ω → Finset (X × X)) (a : ℕ)
    (hS : ∀ t, (Finset.univ.filter (fun w : Ω => t ∈ S w)).card ≤ a) :
    (∑ w : Ω, ∑ t ∈ S w, commonCount G t.1 t.2) ≤ a * (Fintype.card X * D^2) := by
  classical
  let f : X × X → ℕ := fun t => commonCount G t.1 t.2
  calc
    _ = ∑ w : Ω, ∑ t : X × X, if t ∈ S w then f t else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter]
      have h : (Finset.univ.filter (fun t => t ∈ S w)) = S w := by ext; simp
      rw [h]
    _ = ∑ t : X × X, ∑ w : Ω, if t ∈ S w then f t else 0 := Finset.sum_comm
    _ ≤ ∑ t : X × X, a * f t := by
      apply Finset.sum_le_sum
      intro t _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (hS t)
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (a * ·) (total_wedges G D hD)

end Regular

private theorem separable_sum {X Z : Type*} [Fintype X] [Fintype Z]
    (f : X → ℝ) (g : Z → ℝ) :
    (∑ t : X × Z, f t.1 * g t.2) = (∑ x, f x) * ∑ z, g z := by
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]

-- Two applications of Cauchy-Schwarz can control both kinds of mixed
-- triangles even when only one factor has few four-walks.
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

end RectangleOverlay
```
