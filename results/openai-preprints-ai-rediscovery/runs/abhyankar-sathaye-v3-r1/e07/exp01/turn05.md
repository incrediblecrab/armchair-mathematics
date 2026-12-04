```lean
open scoped Polynomial

theorem chart_graph_division
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (π f : A) (u y : R)
    (hn : b π ≠ 0) (hu : u - b f = b π * y)
    (hres : ∀ s : A, b π ∣ b s → π ∣ s) (r : R) :
    (∃ p : A[X], Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) p = b π * r) ↔
    ∃ (s : A) (q : A[X]),
      r = b s + y * Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) q := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  let L : A[X] := Polynomial.X - Polynomial.C f
  have hC (s : A) : E (Polynomial.C s) = b s := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have hL : E L = b π * y := by
    simpa [E, L, Polynomial.eval₂AlgHom_apply] using hu
  change (∃ p : A[X], E p = b π * r) ↔ ∃ (s : A) (q : A[X]), r = b s + y * E q
  constructor
  · rintro ⟨p, hp⟩
    have hd : L ∣ p - Polynomial.C (p.eval f) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (p - Polynomial.C (p.eval f)).eval f = 0
      simp
    obtain ⟨q, hq⟩ := hd
    have he := congrArg E hq
    rw [map_sub, hC, map_mul, hL, hp] at he
    have hb : b (p.eval f) = b π * (r - y * E q) := by
      linear_combination -he
    obtain ⟨s, hs⟩ := hres _ ⟨_, hb⟩
    rw [hs, map_mul b] at he
    refine ⟨s, q, mul_left_cancel₀ hn ?_⟩
    linear_combination he
  · rintro ⟨s, q, hr⟩
    refine ⟨Polynomial.C (π * s) + L * q, ?_⟩
    rw [map_add, hC, map_mul b, map_mul E, hL, hr]
    ring

theorem chart_repair_graph
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (π f : A) (u y : R)
    (hn : b π ≠ 0) (hu : u - b f = b π * y)
    (hres : ∀ s : A, b π ∣ b s → π ∣ s) (r : R)
    (hp : ∃ p : A[X], Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _) p = b π * r) :
    ∃ p : A[X], Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _) p = r := by
  obtain ⟨s, q, hr⟩ := (chart_graph_division b π f u y hn hu hres r).mp hp
  let L : A[X] := Polynomial.C f + Polynomial.C π * Polynomial.X
  have hL : Polynomial.eval₂ b.toRingHom y L = u := by
    simp only [L, Polynomial.eval₂_add, Polynomial.eval₂_C,
      Polynomial.eval₂_mul, Polynomial.eval₂_X]
    change b f + b π * y = u
    linear_combination -hu
  refine ⟨Polynomial.C s + Polynomial.X * q.comp L, ?_⟩
  calc
    _ = b s + y * Polynomial.eval₂ b.toRingHom u q := by
      simp only [Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_add, Polynomial.eval₂_C,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_comp, hL]
    _ = r := by simpa only [Polynomial.eval₂AlgHom_apply] using hr.symm
```
