```lean
private def bernK (u : ℝ) : ℝ :=
  5 + 20*u + 40*u^2 + 40*u^3 + 16*u^4

private def bernA (h X Y : ℝ) : ℝ :=
  17*h^2 - 18*(X-3*Y)*h + 9*(X^2-10*X*Y+5*Y^2)

private def bernB (h X Y : ℝ) : ℝ :=
  17*h^2 - 18*(3*X-Y)*h + 9*(5*X^2-10*X*Y+Y^2)

private def bernGap (u h X Y₀ : ℝ) : ℝ :=
  64*bernK u*(1+u*bernK u)*h^5 -
    bernK u*X*(bernA h X (u*Y₀))^2 -
    (1+u*bernK u)*Y₀*(bernB h X (u*Y₀))^2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem bern_halves (u a b : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bernGap u (2*(a+b)) ((1+u)*a) (a+2*b) ∧
    0 ≤ bernGap u (2*(a+b)) ((1+u)*(a+2*b)) a := by
  constructor <;> unfold bernGap bernA bernB bernK <;> ring_nf <;> positivity

private theorem bern_quintic_ellipse (u s : ℝ) (hu : 0 ≤ u) (hs : 0 ≤ s)
    (ht : s ≤ 1) :
    0 ≤ bernGap u 1 ((1+u)*s) (1-s) := by
  by_cases hm : s ≤ 1/2
  · have hb : 0 ≤ 1/2 - s := by linarith
    have H := (bern_halves u s (1/2-s) hu hs hb).1
    convert H using 1 <;> congr 1 <;> ring
  · have ha : 0 ≤ 1-s := by linarith
    have hb : 0 ≤ s-1/2 := by linarith
    have H := (bern_halves u (1-s) (s-1/2) hu ha hb).2
    convert H using 1 <;> congr 1 <;> ring

private def bernFits (p : ℝ × ℝ) (u : ℝ) : Prop :=
  ∃ s ∈ Set.Icc (0 : ℝ) 1, p.1^2 = (1+u)*s ∧ p.2^2 = u*(1-s)

private theorem bern_root {x y v : ℝ} (hv : 0 ≤ v) (hx : x^2 ≤ 1+v)
    (hxy : v*x^2+(1+v)*y^2 ≤ v*(1+v)) :
    ∃ w ∈ Set.Icc (0 : ℝ) v, bernFits (x,y) w := by
  let L : ℝ := max 0 (x^2-1)
  let F (a : ℝ) := a*(1+a-x^2) - (1+a)*y^2
  have hL : 0 ≤ L := le_max_left _ _
  have hxL : x^2-1 ≤ L := le_max_right _ _
  have hLv : L ≤ v := max_le hv (by linarith)
  have hzero : L*(1+L-x^2) = 0 := by
    rcases le_total (x^2-1) 0 with h | h
    · simp [L,max_eq_left h]
    · rw [show L = x^2-1 from max_eq_right h]
      ring
  have hFL : F L ≤ 0 := by
    dsimp only [F]
    rw [hzero]
    nlinarith only [mul_nonneg (show 0 ≤ 1+L by linarith) (sq_nonneg y)]
  have hFv : 0 ≤ F v := by dsimp only [F]; linarith only [hxy]
  have hc : ContinuousOn F (Set.Icc L v) := by dsimp [F]; fun_prop
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hLv hc
    (show (0 : ℝ) ∈ Set.Icc (F L) (F v) from ⟨hFL,hFv⟩)
  have h0 := hL.trans hw.1
  have h1 := hxL.trans hw.1
  have hp : 0 < 1+w := by linarith
  dsimp only [F] at he
  refine ⟨w,⟨h0,hw.2⟩,x^2/(1+w),⟨by positivity,
    (div_le_iff₀ hp).mpr (by linarith)⟩,?_,?_⟩
  · dsimp only
    field_simp
  · dsimp only
    field_simp [hp.ne']
    linarith only [he]

private noncomputable def bernQPair (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1*bernA 1 (p.1^2) (p.2^2)/8, p.2*bernB 1 (p.1^2) (p.2^2)/8)

private theorem bern_step {p : ℝ × ℝ} {u : ℝ} (hu : 0 ≤ u) (hf : bernFits p u) :
    ∃ w, 0 ≤ w ∧ bernFits (bernQPair p) w ∧ 1+2*w ≤ (1+2*u)^5 := by
  obtain ⟨s,hs,hx,hy⟩ := hf
  let k := bernK u
  let A := bernA 1 (p.1^2) (p.2^2)
  let B := bernB 1 (p.1^2) (p.2^2)
  have hk : 0 < k := by dsimp [k,bernK]; positivity
  have hn := bern_quintic_ellipse u s hu hs.1 hs.2
  simp only [bernGap, one_pow, mul_one] at hn
  rw [← hx, ← hy] at hn
  change 0 ≤ 64*k*(1+u*k) - k*p.1^2*A^2 - (1+u*k)*(1-s)*B^2 at hn
  have hv := mul_nonneg hu hk.le
  have h₁ : (p.1*A/8)^2 ≤ 1+u*k := by
    apply (mul_le_mul_iff_of_pos_left hk).mp
    have hz := mul_nonneg (mul_nonneg (show 0 ≤ 1+u*k by linarith)
      (sub_nonneg.mpr hs.2)) (sq_nonneg B)
    nlinarith only [hn,hz]
  have h₂ : (u*k)*(p.1*A/8)^2 + (1+u*k)*(p.2*B/8)^2 ≤ (u*k)*(1+u*k) := by
    have hm := congrArg (fun t : ℝ => (1+u*k)*t*B^2) hy
    change (1+u*k)*p.2^2*B^2 = (1+u*k)*(u*(1-s))*B^2 at hm
    nlinarith only [mul_nonneg hu hn,hm]
  obtain ⟨w,hw,hwf⟩ := bern_root hv h₁ h₂
  refine ⟨w,hw.1,hwf,?_⟩
  have he : 1+2*(u*k) = (1+2*u)^5 := by dsimp [k,bernK]; ring
  linarith only [he,hw.2]

private theorem bern_iter (n : ℕ) {p : ℝ × ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hf : bernFits p u) :
    ∃ w, 0 ≤ w ∧ bernFits (bernQPair^[n] p) w ∧
      1+2*w ≤ (1+2*u)^(5^n) := by
  induction n with
  | zero => exact ⟨u,hu,hf,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,hf',hle⟩ := ih
    obtain ⟨w,hw,hwf,hpow⟩ := bern_step ha hf'
    refine ⟨w,hw,?_,?_⟩
    · rwa [Function.iterate_succ_apply']
    · calc
        _ ≤ (1+2*a)^5 := hpow
        _ ≤ ((1+2*u)^(5^n))^5 := pow_le_pow_left₀ (by linarith) hle _
        _ = _ := by rw [← pow_mul, pow_succ 5 n]

private theorem bern_envelope (n : ℕ) {p : ℝ × ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hf : bernFits p v) :
    let q := bernQPair^[n] (p.1/2,p.2/2)
    q.1^2 + q.2^2 ≤ (1+v/2)^(5^n) := by
  obtain ⟨s,hs,hx,hy⟩ := hf
  have hv4 : 0 ≤ v/4 := by positivity
  have hX : (p.1/2)^2 ≤ (1+v/4)*s := by nlinarith only [hx,hs.1]
  have hY : (p.2/2)^2 = (v/4)*(1-s) := by nlinarith only [hy]
  have hXX : (p.1/2)^2 ≤ 1+v/4 :=
    hX.trans (le_of_sub_nonneg (by
      nlinarith only [mul_nonneg (show 0 ≤ 1+v/4 by linarith) (sub_nonneg.mpr hs.2)]))
  have hXY : (v/4)*(p.1/2)^2 + (1+v/4)*(p.2/2)^2 ≤ (v/4)*(1+v/4) := by
    rw [hY]
    nlinarith only [mul_le_mul_of_nonneg_left hX hv4]
  obtain ⟨w,hw,hwf⟩ := bern_root hv4 hXX hXY
  obtain ⟨b,hb,⟨t,ht,htx,hty⟩,hpow⟩ := bern_iter n hw.1 hwf
  change (bernQPair^[n] (p.1/2,p.2/2)).1^2 +
    (bernQPair^[n] (p.1/2,p.2/2)).2^2 ≤ _
  rw [htx,hty]
  calc
    _ ≤ 1+2*b := by nlinarith only [ht.2,hb]
    _ ≤ (1+2*w)^(5^n) := hpow
    _ ≤ _ := pow_le_pow_left₀ (by linarith only [hw.1]) (by linarith only [hw.2]) _

private theorem bern_focal {p : ℝ × ℝ} {a b : ℝ}
    (hp : (p.1+1)^2+p.2^2 = (a+b)^2)
    (hm : (p.1-1)^2+p.2^2 = (a-b)^2)
    (hb : b^2 ≤ 1) : bernFits p (a^2-1) := by
  have hx : p.1 = a*b := by nlinarith only [hp,hm]
  refine ⟨b^2,⟨sq_nonneg _,hb⟩,?_,?_⟩
  · rw [hx]
    ring
  · rw [hx] at hp
    nlinarith only [hp]

private theorem bern_circle (n : ℕ) {p : ℝ × ℝ} {a b ρ : ℝ}
    (ha : 1 ≤ a^2) (hb : b^2 ≤ 1) (hr : ρ*a = 1)
    (hp : (p.1+1)^2+p.2^2 = (a+b)^2)
    (hm : (p.1-1)^2+p.2^2 = (a-b)^2) :
    let q := bernQPair^[n] (p.1/2,p.2/2)
    (ρ^2)^(5^n) * (q.1^2+q.2^2) ≤ ((1+ρ^2)/2)^(5^n) := by
  have h := bern_envelope n (sub_nonneg.mpr ha) (bern_focal hp hm hb)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (ρ^2)^(5^n) by positivity)
  have he : ρ^2 * (1+(a^2-1)/2) = (1+ρ^2)/2 := by
    nlinarith only [congrArg (fun t : ℝ => t^2) hr]
  simpa only [← mul_pow, he] using hh
```
