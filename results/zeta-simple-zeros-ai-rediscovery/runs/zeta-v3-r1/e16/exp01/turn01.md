```lean
namespace QuadraticBox

open scoped ComplexConjugate

noncomputable def disc (Z : Multiset ℂ) (a : ℂ) : ℂ :=
  2 * (Z.map (fun w => (w - a)^2)).sum - ((Z.map (fun w => w - a)).sum)^2

theorem disc_pair (u v a : ℂ) :
    disc (u ::ₘ {v}) a = (u - v)^2 := by
  simp [disc] <;> ring

theorem trichotomy (Z : Multiset ℂ) (a : ℂ) (hc : Z.card = 2)
    (hs : ∀ w ∈ Z, conj w ∈ Z) :
    ∃ u v : ℂ, Z = u ::ₘ {v} ∧
      ((u = v ∧ u.im = 0 ∧ disc Z a = 0) ∨
       (u ≠ v ∧ u.im = 0 ∧ v.im = 0 ∧ 0 < (disc Z a).re) ∨
       (v = conj u ∧ u.im ≠ 0 ∧ (disc Z a).re = -4 * u.im^2 ∧
         (disc Z a).re < 0)) := by
  classical
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℂ, Z = u ::ₘ {v} := by
    induction Z using Multiset.induction_on with
    | empty => simp at hc
    | cons u s _ =>
      simp only [Multiset.card_cons] at hc
      obtain ⟨v, rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
      exact ⟨u, v, rfl⟩
  have hu : conj u = u ∨ conj u = v := by simpa using hs u (by simp)
  have hv : conj v = u ∨ conj v = v := by simpa using hs v (by simp)
  have fixed_im (w : ℂ) (h : conj w = w) : w.im = 0 := by
    have e := congrArg Complex.im h
    simp only [Complex.conj_im] at e
    linarith
  refine ⟨u, v, rfl, ?_⟩
  rw [disc_pair]
  by_cases he : u = v
  · subst v
    exact Or.inl ⟨rfl, fixed_im u (by simpa using hu), by simp⟩
  rcases hu with hfix | hswap
  · have hfix' : conj v = v := hv.resolve_left (by
      intro h
      have hh := congrArg (starRingEnd ℂ) (h.trans hfix.symm)
      exact he (by simpa using hh.symm))
    have hi := fixed_im u hfix
    have hj := fixed_im v hfix'
    have hr : u.re ≠ v.re := fun h => he (Complex.ext h (hi.trans hj.symm))
    refine Or.inr (Or.inl ⟨he, hi, hj, ?_⟩)
    simpa [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im, hi, hj] using
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
  · have hi : u.im ≠ 0 := by
      intro hz
      apply he
      rw [← hswap]
      apply Complex.ext <;> simp [hz]
    have hd : ((u - v)^2).re = -4 * u.im^2 := by
      rw [← hswap]
      simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]
      ring
    exact Or.inr (Or.inr ⟨hswap.symm, hi, hd, by
      rw [hd]
      linarith [sq_pos_of_ne_zero hi]⟩)

end QuadraticBox
```
