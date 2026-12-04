```lean
open scoped ComplexConjugate

noncomputable def hurwitzPacketNode (s : ℂ) : ℂ := -Complex.I * (s - 1 / 2)

noncomputable def hurwitzPacketDisc (s t : ℂ) : ℂ :=
  2 * (hurwitzPacketNode s ^ 2 + hurwitzPacketNode t ^ 2) -
    (hurwitzPacketNode s + hurwitzPacketNode t) ^ 2

theorem hurwitzPacketDisc_re (s t : ℂ) :
    (hurwitzPacketDisc s t).re = (s.im - t.im)^2 - (s.re - t.re)^2 := by
  have h : hurwitzPacketDisc s t = -(s - t)^2 := calc
    _ = Complex.I ^ 2 * (s - t)^2 := by unfold hurwitzPacketDisc hurwitzPacketNode; ring
    _ = _ := by rw [Complex.I_sq]; ring
  rw [h]
  simp only [pow_two, Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im] <;> ring

theorem hurwitzPacketDisc_pos_iff {s t : ℂ}
    (hs : 1 - conj s = s ∨ 1 - conj s = t)
    (ht : 1 - conj t = t ∨ 1 - conj t = s) :
    0 < (hurwitzPacketDisc s t).re ↔ s.re = 1 / 2 ∧ t.re = 1 / 2 ∧ s ≠ t := by
  rw [hurwitzPacketDisc_re]
  have fixed (v : ℂ) (h : 1 - conj v = v) : v.re = 1 / 2 := by
    have e := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at e
    linarith
  have height (v w : ℂ) (h : 1 - conj v = w) : v.im = w.im := by
    simpa only [Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub, neg_neg]
      using congrArg Complex.im h
  constructor
  · intro h
    have hi : s.im ≠ t.im := by
      intro e
      rw [e, sub_self] at h
      nlinarith only [h, sq_nonneg (s.re - t.re)]
    exact ⟨fixed s (hs.resolve_right (fun e => hi (height s t e))),
      fixed t (ht.resolve_right (fun e => hi (height t s e).symm)),
      fun e => hi (congrArg Complex.im e)⟩
  · rintro ⟨h₁, h₂, hne⟩
    have hi : s.im ≠ t.im := fun e => hne (Complex.ext (h₁.trans h₂.symm) e)
    have hdiff : s.im - t.im ≠ 0 := sub_ne_zero.mpr hi
    simpa [h₁, h₂] using (sq_pos_of_ne_zero hdiff)

theorem notP_iff_hurwitz_negative_packet :
    ¬ P ↔ ∃ s t : ℂ, 0 < s.re ∧ s.re < 1 ∧ 0 < t.re ∧ t.re < 1 ∧
      riemannZeta s = 0 ∧ riemannZeta t = 0 ∧ t = 1 - conj s ∧
      (hurwitzPacketDisc s t).re < 0 := by
  have nontriv {v : ℂ} (h : 0 < v.re) : ¬ ∃ n : ℕ, v = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at h <;>
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have not_one {v : ℂ} (h : v.re < 1) : v ≠ 1 := by
    rintro rfl
    simpa using h
  constructor
  · intro hn
    obtain ⟨s, hl, hu, hz⟩ := counterexample_in_right_strip.mp hn
    have hsl : 0 < s.re := by linarith
    let t := 1 - conj s
    have hr : t.re = 1 - s.re := by simp [t, Complex.sub_re]
    have hi : t.im = s.im := by simp [t, Complex.sub_im]
    have href := reflect_nontrivial_zero hz (nontriv hsl) (not_one hu)
    have hconj : riemannZeta (conj (1 - s)) = 0 := by
      rw [riemannZeta_conj, href, map_zero]
    have ht : riemannZeta t = 0 := by simpa only [t, map_sub, map_one] using hconj
    refine ⟨s, t, hsl, hu, by linarith only [hr, hu], by linarith only [hr, hsl],
      hz, ht, rfl, ?_⟩
    rw [hurwitzPacketDisc_re, hi, hr, sub_self]
    have hp : 0 < s.re - (1 - s.re) := by linarith
    nlinarith only [sq_pos_of_pos hp]
  · rintro ⟨s, t, hsl, hsu, htl, htu, hz, hw, _, hd⟩ hP
    rw [hurwitzPacketDisc_re, hP s hz (nontriv hsl) (not_one hsu),
      hP t hw (nontriv htl) (not_one htu)] at hd
    nlinarith only [hd, sq_nonneg (s.im - t.im)]
```
