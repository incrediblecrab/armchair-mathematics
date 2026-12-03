```lean
namespace DemandTest

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def lengths : List (X × X) → ℝ
  | [] => 0
  | p :: t => dist p.1 p.2 + lengths t

noncomputable def gaps (x : X) (t : List (X × X)) (y : X) : ℝ :=
  match t with
  | [] => dist x y
  | p :: s => dist x p.1 + gaps p.2 s y

def spaced (p : X × X) : List (X × X) → Prop
  | [] => True
  | q :: t =>
    5 * max (dist p.1 p.2) (dist q.1 q.2) ≤ dist p.2 q.1 ∧ spaced q t

theorem gaps_nonneg (x y : X) (t : List (X × X)) : 0 ≤ gaps x t y := by
  induction t generalizing x with
  | nil => exact dist_nonneg
  | cons p t ih => exact add_nonneg dist_nonneg (ih p.2)

theorem chord (x y : X) (t : List (X × X)) :
    dist x y ≤ gaps x t y + lengths t := by
  induction t generalizing x with
  | nil => simp [gaps, lengths]
  | cons p t ih =>
    have h := ih p.2
    have h₁ := dist_triangle x p.1 y
    have h₂ := dist_triangle p.1 p.2 y
    simp only [gaps, lengths]
    linarith

theorem charge_tail (p : X × X) (t : List (X × X)) (y : X) (h : spaced p t) :
    5 * lengths t ≤ gaps p.2 t y := by
  induction t generalizing p with
  | nil => simpa [lengths, gaps] using (dist_nonneg : 0 ≤ dist p.2 y)
  | cons q t ih =>
    obtain ⟨hs, ht⟩ := h
    have hr := ih q ht
    have hq := le_max_right (dist p.1 p.2) (dist q.1 q.2)
    simp only [lengths, gaps]
    linarith

theorem two_generation_block (x y : X) (B : ℝ) (t : List (X × X))
    (hB : B ≤ dist x y)
    (hf : ∀ p ∈ t, 4 * dist p.1 p.2 ≤ B)
    (hs : ∀ p s, t = p :: s → spaced p s) :
    5 * (B + lengths t) ≤ 9 * gaps x t y := by
  have hc := chord x y t
  cases t with
  | nil =>
    simp only [lengths, gaps] at *
    linarith [show 0 ≤ dist x y from dist_nonneg]
  | cons p t =>
    have hsp := hs p t rfl
    cases t with
    | nil =>
      have hp := hf p (by simp)
      simp only [lengths, add_zero] at hc ⊢
      linarith [show 0 ≤ dist p.1 p.2 from dist_nonneg]
    | cons q s =>
      have ht := charge_tail p (q :: s) y hsp
      have hfirst := hsp.1
      have hp := le_max_left (dist p.1 p.2) (dist q.1 q.2)
      have htail := gaps_nonneg q.2 y s
      have hstart : 0 ≤ dist x p.1 := dist_nonneg
      simp only [lengths, gaps] at hc ht ⊢
      linarith

end DemandTest
```
