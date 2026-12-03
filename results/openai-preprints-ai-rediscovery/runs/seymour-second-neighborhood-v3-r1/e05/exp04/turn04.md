```lean
namespace ThreeResiduals

-- Rows are (p,-a,-b), (-c,q,-d), (-e,-f,r).
def delta (p q r a b c d e f : ℚ) : ℚ :=
  p*q*r - a*c*r - b*e*q - d*f*p - a*d*e - b*c*f

theorem det_formula (p q r a b c d e f : ℚ) :
    Matrix.det (!![p, -a, -b; -c, q, -d; -e, -f, r] : Matrix (Fin 3) (Fin 3) ℚ) =
      delta p q r a b c d e f := by
  rw [Matrix.det_fin_three]
  simp [delta] <;> ring

-- Row sums of the adjugate. When delta > 0, all three are positive
-- and multiplication by the residual gives delta times the all-ones vector.
theorem positive_test (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hdet : 0 < delta p q r a b c d e f) :
    ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      p*u-a*v-b*w = delta p q r a b c d e f ∧
      q*v-c*u-d*w = delta p q r a b c d e f ∧
      r*w-e*u-f*v = delta p q r a b c d e f := by
  have force (k m s : ℚ) (hk : 0 ≤ k) (hs : 0 ≤ s)
      (h : delta p q r a b c d e f = k*m-s) : 0 < m := by
    by_contra! hn
    linarith only [hdet, h, hs, mul_nonpos_of_nonneg_of_nonpos hk hn]
  have h₀ : 0 < q*r-d*f :=
    force p _ (a*c*r+b*e*q+a*d*e+b*c*f) hp.le (by positivity)
      (by unfold delta; ring)
  have h₁ : 0 < p*r-b*e :=
    force q _ (a*c*r+d*f*p+a*d*e+b*c*f) hq.le (by positivity)
      (by unfold delta; ring)
  have h₂ : 0 < p*q-a*c :=
    force r _ (b*e*q+d*f*p+a*d*e+b*c*f) hr.le (by positivity)
      (by unfold delta; ring)
  refine ⟨(q*r-d*f)+(a*r+b*f)+(a*d+b*q),
    (p*r-b*e)+(c*r+d*e)+(p*d+b*c),
    (p*q-a*c)+(c*f+q*e)+(p*f+a*e), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₀ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₁ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₂ (by positivity)) (by positivity)
  all_goals unfold delta; ring

theorem glue_iff (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z ∧
      p*x-c*y-e*z ≤ 0 ∧ q*y-a*x-f*z ≤ 0 ∧ r*z-b*x-d*y ≤ 0) ↔
      delta p q r a b c d e f ≤ 0 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hs,h₀,h₁,h₂⟩
    by_contra! hdet
    obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew⟩ :=
      positive_test p q r a b c d e f hp hq hr ha hb hc hd he hf hdet
    have H : (x+y+z) * delta p q r a b c d e f ≤ 0 := calc
      _ = x*(p*u-a*v-b*w) + y*(q*v-c*u-d*w) + z*(r*w-e*u-f*v) := by
        rw [eu, ev, ew]; ring
      _ = (p*x-c*y-e*z)*u + (q*y-a*x-f*z)*v + (r*z-b*x-d*y)*w := by ring
      _ ≤ 0 := add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₀ hu.le)
        (mul_nonpos_of_nonpos_of_nonneg h₁ hv.le))
        (mul_nonpos_of_nonpos_of_nonneg h₂ hw.le)
    exact (not_lt_of_ge H) (mul_pos hs hdet)
  · intro hdet
    by_cases hm : 0 < q*r-d*f
    · have h₁ : 0 ≤ a*r+b*f := by positivity
      have h₂ : 0 ≤ a*d+b*q := by positivity
      refine ⟨q*r-d*f, a*r+b*f, a*d+b*q, hm.le, h₁, h₂,
        by linarith only [hm,h₁,h₂], ?_, ?_, ?_⟩
      · calc
          _ = delta p q r a b c d e f := by unfold delta; ring
          _ ≤ 0 := hdet
      · apply le_of_eq; ring
      · apply le_of_eq; ring
    · refine ⟨0,r,d,le_rfl,hr.le,hd,by linarith,?_,?_,?_⟩
      · nlinarith only [mul_nonneg hc hr.le, mul_nonneg he hd]
      · linarith only [not_lt.mp hm, mul_comm d f]
      · apply le_of_eq; ring

end ThreeResiduals
```
