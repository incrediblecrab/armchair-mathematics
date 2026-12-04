```lean
namespace WallBrightness

abbrev V := Fin 3 → ℝ

def dot (a x : V) : ℝ := a 0*x 0 + a 1*x 1 + a 2*x 2

def cross (a b : V) : V :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def price {ι : Type*} [Fintype ι] (n : ι → V) (x : V) : ℝ :=
  ∑ i, |dot (n i) x|

private theorem dot_add' (a x y : V) :
    dot a (x+y) = dot a x + dot a y := by simp [dot] <;> ring

private theorem dot_smul_left' (t : ℝ) (a x : V) :
    dot (t • a) x = t * dot a x := by simp [dot, smul_eq_mul] <;> ring

private theorem dot_smul_right' (t : ℝ) (a x : V) :
    dot a (t • x) = t * dot a x := by simp [dot, smul_eq_mul] <;> ring

private theorem dot_sum' {ι : Type*} [Fintype ι] (a : ι → V) (x : V) :
    dot (∑ i, a i) x = ∑ i, dot (a i) x := by
  simp [dot, Finset.sum_apply, Finset.sum_mul, Finset.sum_add_distrib]

private theorem tangent (g : V) : ∃ v : V, v ≠ 0 ∧ dot g v = 0 := by
  by_cases h : g 0 = 0
  · refine ⟨![1,0,0], ?_, by simp [dot,h]⟩
    intro he
    have H := congrFun he 0
    norm_num at H
  · refine ⟨![-g 1,g 0,0], ?_, by simp [dot] <;> ring⟩
    intro he
    exact h (by simpa using congrFun he 1)

private theorem blocking_wall {ι : Type*} [Fintype ι] (n : ι → V)
    (sep : ∀ v : V, v ≠ 0 → ∃ i, dot (n i) v ≠ 0)
    (p v : V) (hp : ∀ i, 0 ≤ dot (n i) p)
    (hv : v ≠ 0) (hgv : dot (∑ i, n i) v = 0) :
    ∃ q : V, (∀ i, 0 ≤ dot (n i) q) ∧ dot p p ≤ dot q q ∧
      (∀ a : V, dot a v = 0 → dot a q = dot a p) ∧
      ∃ i, dot (n i) v ≠ 0 ∧ dot (n i) q = 0 := by
  classical
  obtain ⟨e, he, hep⟩ : ∃ e : ℝ, e ≠ 0 ∧ 0 ≤ e * dot p v := by
    by_cases h : 0 ≤ dot p v
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using (neg_nonneg.mpr (le_of_not_ge h))⟩
  let w := e • v
  have hw : w ≠ 0 := smul_ne_zero he hv
  have hgw : dot (∑ i, n i) w = 0 := by simp [w, dot_smul_right', hgv]
  have hpw : 0 ≤ dot p w := by simpa [w, dot_smul_right'] using hep
  have hit : ∃ i, dot (n i) w < 0 := by
    by_contra! H
    obtain ⟨j,hj⟩ := sep w hw
    have hle : dot (n j) w ≤ ∑ i, dot (n i) w :=
      Finset.single_le_sum (fun i _ => H i) (Finset.mem_univ j)
    rw [← dot_sum', hgw] at hle
    exact hj (le_antisymm hle (H j))
  let S := Finset.univ.filter (fun i : ι => dot (n i) w < 0)
  let time (i : ι) := dot (n i) p / -dot (n i) w
  obtain ⟨j,hj⟩ := hit
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  obtain ⟨i,hiS,hmin⟩ := Finset.exists_min_image S time ⟨j,hjS⟩
  have hi : dot (n i) w < 0 := (Finset.mem_filter.mp hiS).2
  have ht : 0 ≤ time i := div_nonneg (hp i) (neg_pos.mpr hi).le
  let q := p + time i • w
  have eval' (a : V) : dot a q = dot a p + time i * dot a w := by
    rw [show q = p + time i • w from rfl, dot_add', dot_smul_right']
  refine ⟨q, ?_, ?_, ?_, i, ?_, ?_⟩
  · intro l
    rw [eval']
    by_cases hl : dot (n l) w < 0
    · have hS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
      have H : time i * -dot (n l) w ≤ dot (n l) p :=
        (le_div_iff₀ (neg_pos.mpr hl)).mp (hmin l hS)
      linarith only [H]
    · exact add_nonneg (hp l) (mul_nonneg ht (le_of_not_gt hl))
  · have hn : 0 ≤ dot w w := by
      unfold dot
      nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have HQ : dot q q = dot p p + 2*time i*dot p w + (time i)^2*dot w w := by
      simp [dot,q,smul_eq_mul] <;> ring
    rw [HQ]
    nlinarith only [mul_nonneg ht hpw, mul_nonneg (sq_nonneg (time i)) hn]
  · intro a ha
    simp [eval',w,dot_smul_right',ha]
  · intro H
    exact hi.ne (by simp [w,dot_smul_right',H])
  · have H : time i * -dot (n i) w = dot (n i) p :=
      div_mul_cancel₀ _ (neg_pos.mpr hi).ne'
    rw [eval']
    linarith only [H]

/-- For a spanning facet-area list, checking a squared shadow lower bound only
requires the pairwise cross products. No supplied list of polar vertices is needed. -/
theorem finite_cross_price_test {ι : Type*} [Fintype ι] (n : ι → V)
    (sep : ∀ v : V, v ≠ 0 → ∃ i, dot (n i) v ≠ 0)
    (k : ℝ) (hk : 0 ≤ k) :
    (∀ x : V, k * dot x x ≤ (price n x)^2) ↔
      ∀ i j, k * dot (cross (n i) (n j)) (cross (n i) (n j)) ≤
        (price n (cross (n i) (n j)))^2 := by
  classical
  constructor
  · exact fun H i j => H _
  intro test x
  by_cases hx : x = 0
  · subst x
    simpa [dot] using sq_nonneg (price n (0 : V))
  have scale (u : V) (hu : k * dot u u ≤ (price n u)^2) (t : ℝ) :
      k * dot (t • u) (t • u) ≤ (price n (t • u))^2 := by
    have he : price n (t • u) = |t| * price n u := by
      simp only [price, dot_smul_right', abs_mul, Finset.mul_sum]
    rw [dot_smul_left', dot_smul_right', he, mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  let s (i : ι) : ℝ := if dot (n i) x < 0 then -1 else 1
  let m (i : ι) := s i • n i
  let G := ∑ i, m i
  have hs (i : ι) : |s i| = 1 := by by_cases h : dot (n i) x < 0 <;> simp [s,h]
  have hm (i : ι) (u : V) : |dot (m i) u| = |dot (n i) u| := by
    simp [m,dot_smul_left',abs_mul,hs]
  have hsep (v : V) (hv : v ≠ 0) : ∃ i, dot (m i) v ≠ 0 := by
    obtain ⟨i,hi⟩ := sep v hv
    refine ⟨i, fun H => hi (abs_eq_zero.mp ?_)⟩
    rw [← hm, H, abs_zero]
  have hstart (i : ι) : 0 ≤ dot (m i) x := by
    by_cases h : dot (n i) x < 0
    · simpa [m,s,h,dot_smul_left'] using h.le
    · simpa [m,s,h,dot_smul_left'] using (le_of_not_gt h)
  have heq (u : V) (hu : ∀ i, 0 ≤ dot (m i) u) : price n u = dot G u := by
    rw [show G = ∑ i, m i from rfl, dot_sum']
    exact Finset.sum_congr rfl fun i _ => (hm i u).symm.trans (abs_of_nonneg (hu i))
  have hGx : 0 < dot G x := by
    rw [← heq x hstart]
    obtain ⟨i,hi⟩ := sep x hx
    exact (abs_pos.mpr hi).trans_le
      (Finset.single_le_sum (f := fun j => |dot (n j) x|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨v,hv,hGv⟩ := tangent G
  obtain ⟨p,hp,hxp,keep,i,hi,Ei⟩ := blocking_wall m hsep x v hstart hv hGv
  let w := cross G (m i)
  have hw : w ≠ 0 := by
    intro H
    have H₁ : dot w (cross x v) =
        dot G x * dot (m i) v - dot G v * dot (m i) x := by
      simp [dot,w,cross] <;> ring
    rw [H, hGv, zero_mul, sub_zero] at H₁
    exact (mul_ne_zero hGx.ne' hi) (H₁.symm.trans (by simp [dot]))
  have hGw : dot G w = 0 := by simp [dot,w,cross] <;> ring
  have hiw : dot (m i) w = 0 := by simp [dot,w,cross] <;> ring
  obtain ⟨y,hy,hpy,keep',j,hj,Ej⟩ := blocking_wall m hsep p w hp hw hGw
  have Ei' := (keep' (m i) hiw).trans Ei
  let ray := cross (m i) (m j)
  have hdet : dot G ray ≠ 0 := by
    have H : dot G ray = dot (m j) w := by simp [dot,ray,cross,w] <;> ring
    rwa [H]
  have rep : y = (dot G y / dot G ray) • ray := by
    funext r
    have H : dot G ray * y r = dot G y * ray r +
        dot (m i) y * cross (m j) G r + dot (m j) y * cross G (m i) r := by
      fin_cases r <;> simp [dot,ray,cross] <;> ring
    rw [Ei', Ej, zero_mul, zero_mul, add_zero, add_zero] at H
    change y r = (dot G y / dot G ray) * ray r
    field_simp [hdet]
    nlinarith only [H]
  have rayEq : ray = (s i*s j) • cross (n i) (n j) := by
    funext r
    fin_cases r <;> simp [ray,cross,m,smul_eq_mul] <;> ring
  have hr : k * dot ray ray ≤ (price n ray)^2 := by
    rw [rayEq]
    exact scale _ (test i j) _
  have hy' : k * dot y y ≤ (price n y)^2 := by
    rw [rep]
    exact scale _ hr _
  rw [heq y hy, keep' G hGw, keep G hGv, ← heq x hstart] at hy'
  exact (mul_le_mul_of_nonneg_left (hxp.trans hpy) hk).trans hy'

end WallBrightness
```
