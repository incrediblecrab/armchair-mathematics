```lean
private theorem needle_secant_algebra (H D L K T J : ℝ)
    (hD : 0 ≤ D) (hDH : D ≤ H) (hH : H ≤ 3) (hT : 0 ≤ T)
    (he : (H-L-K)*D = T) (hj : (J-D)*D = T) :
    (L+K+T)*D^2 ≤ H*J^2 := by
  have hc : 0 ≤ D+2*H-D^2 := by
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr (hDH.trans hH)), hDH]
  have hid : H*J^2-(L+K+T)*D^2 =
      H*(J-D)^2 + T*(D+2*H-D^2) := by
    linear_combination D*he + 2*H*hj
  exact sub_nonneg.mp (hid ▸ add_nonneg
    (mul_nonneg (hD.trans hDH) (sq_nonneg _)) (mul_nonneg hT hc))

theorem needle_optimal_kernel_secant (k s l : ℝ)
    (hk : 0 < k) (hk' : k^2 ≤ 2) (hl : 0 < l) (hs : |s|+l ≤ 1) :
    ((s+l)/Real.sqrt (k^2+(s+l)^2) - (s-l)/Real.sqrt (k^2+(s-l)^2))/(2*l)
      ≤ 1/Real.sqrt (l^2+k^2*(1+s^2)) := by
  let A := Real.sqrt (k^2+(s+l)^2)
  let B := Real.sqrt (k^2+(s-l)^2)
  let M := (A+B)/2
  let d := (A-B)/2
  let D := M^2-s^2
  have hA2 : A^2 = k^2+(s+l)^2 := Real.sq_sqrt (by positivity)
  have hB2 : B^2 = k^2+(s-l)^2 := Real.sq_sqrt (by positivity)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hM : 0 < M := by dsimp [M]; positivity
  have hmajor (x : ℝ) : |x| < Real.sqrt (k^2+x^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith only [sq_pos_of_pos hk])
  have h₁ := hmajor (s+l)
  have h₂ := hmajor (s-l)
  change |s+l| < A at h₁
  change |s-l| < B at h₂
  have hMp : 0 < M+s := by
    dsimp [M]; linarith only [h₁,h₂,neg_le_abs (s+l),neg_le_abs (s-l)]
  have hMm : 0 < M-s := by
    dsimp [M]; linarith only [h₁,h₂,le_abs_self (s+l),le_abs_self (s-l)]
  have hD : 0 < D := by dsimp [D]; nlinarith only [mul_pos hMp hMm]
  have hab₁ : |s+l| ≤ 1 := (abs_add_le _ _).trans (by rwa [abs_of_pos hl])
  have hab₂ : |s-l| ≤ 1 := (abs_sub _ _).trans (by rwa [abs_of_pos hl])
  have hbound : M^2 ≤ 3 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hab₁ 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) hab₂ 2
    rw [sq_abs] at hu hv
    dsimp [M]
    nlinarith only [hu,hv,hk',hA2,hB2,sq_nonneg (A-B)]
  have hMd : M*d = s*l := by dsimp [M,d]; nlinarith only [hA2,hB2]
  have hadd : M^2+d^2 = k^2+s^2+l^2 := by
    dsimp [M,d]; nlinarith only [hA2,hB2]
  have hJ : A*B = M^2-d^2 := by dsimp [M,d]; ring
  have he : (s^2-d^2)*D = s^2*k^2 := by
    dsimp only [D]
    linear_combination s^2*hadd - (M*d+s*l)*hMd
  have hsq := needle_secant_algebra (M^2) D (l^2) (k^2) (s^2*k^2) (A*B)
    hD.le (by dsimp [D]; linarith only [sq_nonneg s]) hbound (by positivity)
    (by linear_combination he + D*hadd)
    (by rw [hJ]; convert he using 2 <;> dsimp [D] <;> ring)
  let R := Real.sqrt (l^2+k^2*(1+s^2))
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R^2 = l^2+k^2*(1+s^2) := Real.sq_sqrt (by positivity)
  have hmul : D*R ≤ M*(A*B) := by
    have hh : (D*R)^2 ≤ (M*(A*B))^2 := by
      rw [mul_pow D R, hR2]
      nlinarith only [hsq]
    nlinarith only [hh, mul_pos hM (mul_pos hA hB), mul_pos hD hR,
      sq_nonneg (D*R-M*(A*B))]
  have hnum : ((s+l)*B-(s-l)*A)*M = (2*l)*D := by
    have ea : A = M+d := by dsimp [M,d]; ring
    have eb : B = M-d := by dsimp [M,d]; ring
    rw [ea,eb]
    dsimp only [D]
    linear_combination -2*s*hMd
  change ((s+l)/A-(s-l)/B)/(2*l) ≤ 1/R
  calc
    _ = ((s+l)*B-(s-l)*A)/((2*l)*(A*B)) := by field_simp <;> ring
    _ = D/(M*(A*B)) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      linear_combination (A*B)*hnum
    _ ≤ 1/R := (div_le_div_iff₀ (by positivity) hR).2 (by simpa using hmul)

private theorem needle_root_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun z : ℝ => Real.sqrt (k^2+z^2))
      (x / Real.sqrt (k^2+x^2)) x := by
  have hp : 0 < k^2+x^2 := by positivity
  convert (((hasDerivAt_const x (k^2)).add ((hasDerivAt_id x).pow 2)).sqrt hp.ne') using 1 <;>
    dsimp <;> ring

theorem needle_kernel_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z / Real.sqrt (k^2+z^2))
      (k^2 / (Real.sqrt (k^2+x^2))^3) x := by
  let R := Real.sqrt (k^2+x^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
  convert (hasDerivAt_id x).div (needle_root_deriv hk x) hR.ne' using 1
  · funext z; rfl
  · change k^2/R^3 = (1*R-x*(x/R))/R^2
    rw [show k^2 = R^2-x^2 by linarith only [hR2]]
    field_simp [hR.ne']

private theorem needle_kernel_cont {k : ℝ} (hk : 0 < k) :
    Continuous (fun x : ℝ => k^2/(Real.sqrt (k^2+x^2))^3) := by
  have hR : Continuous (fun x : ℝ => Real.sqrt (k^2+x^2)) := by fun_prop
  exact (continuous_const : Continuous (fun _ : ℝ => k^2)).div (hR.pow 3)
    (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity : 0 < k^2+x^2)).ne')

private theorem needle_mass_integrand_cont {k : ℝ} (hk : 0 < k) :
    Continuous (fun x : ℝ => 2*x^2/Real.sqrt (k^2+x^2)) := by
  have hN : Continuous (fun x : ℝ => 2*x^2) := by fun_prop
  have hR : Continuous (fun x : ℝ => Real.sqrt (k^2+x^2)) := by fun_prop
  exact hN.div hR (fun x => (Real.sqrt_pos.mpr (by positivity : 0 < k^2+x^2)).ne')

theorem needle_kernel_interval {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (∫ x : ℝ in a..b, k^2/(Real.sqrt (k^2+x^2))^3) =
      b/Real.sqrt (k^2+b^2) - a/Real.sqrt (k^2+a^2) := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => needle_kernel_deriv hk x)
    ((needle_kernel_cont hk).intervalIntegrable a b)

private theorem needle_mass_primitive_deriv {k : ℝ} (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (fun z : ℝ => z*Real.sqrt (k^2+z^2) -
      k^2*Real.log (z+Real.sqrt (k^2+z^2))) (2*x^2/Real.sqrt (k^2+x^2)) x := by
  let R := Real.sqrt (k^2+x^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < x+R := add_pos_of_nonneg_of_pos hx hR
  have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
  have hd := needle_root_deriv hk x
  convert ((hasDerivAt_id x).mul hd).sub
    ((hasDerivAt_const x (k^2)).mul (((hasDerivAt_id x).add hd).log hp.ne')) using 1
  · funext z; rfl
  · change 2*x^2/R =
      1*R+x*(x/R) - (0*Real.log (x+R) + k^2*((1+x/R)/(x+R)))
    rw [show k^2 = R^2-x^2 by linarith only [hR2]]
    field_simp [hp.ne', hR.ne'] <;> ring

theorem needle_kernel_mass_exact {k : ℝ} (hk : 0 < k) :
    (∫ x : ℝ in 0..1, 2*x^2/Real.sqrt (k^2+x^2)) =
      Real.sqrt (1+k^2) - k^2*Real.log ((1+Real.sqrt (1+k^2))/k) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun x hx => needle_mass_primitive_deriv hk x
      (show 0 ≤ x from (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hx).1))
    ((needle_mass_integrand_cont hk).intervalIntegrable 0 1)
  rw [Real.log_div (by positivity) hk.ne']
  simp [Real.sqrt_sq hk.le, add_comm (k^2) 1, mul_sub] at h ⊢
  linarith only [h]

theorem needle_kernel_weighted_mass {k : ℝ} (hk : 0 < k) :
    (∫ x : ℝ in 0..1, (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3)) =
      Real.sqrt (1+k^2) - k^2*Real.log ((1+Real.sqrt (1+k^2))/k) := by
  have hW : Continuous (fun x : ℝ => (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3)) :=
    (show Continuous (fun x : ℝ => 1-x^2) by fun_prop).mul (needle_kernel_cont hk)
  have hI := hW.intervalIntegrable (μ := volume) 0 1
  have hJ := (needle_mass_integrand_cont hk).intervalIntegrable (μ := volume) 0 1
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (1-y^2)*(y/Real.sqrt (k^2+y^2)))
      ((1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3) - 2*x^2/Real.sqrt (k^2+x^2)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).mul
      (needle_kernel_deriv hk x)) using 1
    all_goals first | rfl | (change
      (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3) - 2*x^2/Real.sqrt (k^2+x^2) =
      (0 - ↑(2 : ℕ) * x^(2-1 : ℕ) * 1) * (x/Real.sqrt (k^2+x^2)) +
        (1-x^2)*(k^2/(Real.sqrt (k^2+x^2))^3); ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun x _ => hd x) (hI.sub hJ)
  rw [intervalIntegral.integral_sub hI hJ, needle_kernel_mass_exact hk] at h
  have hz : (1-(1:ℝ)^2)*(1/Real.sqrt (k^2+1^2)) -
      (1-(0:ℝ)^2)*(0/Real.sqrt (k^2+0^2)) = 0 := by norm_num
  exact sub_eq_zero.mp (h.trans hz)

theorem needle_scalar_optimum {k : ℝ} (hk : 0 < k) (hk' : k^2 ≤ 2) :
    IsGreatest {m : ℝ | ∃ W : ℝ → ℝ, Continuous W ∧
        (∀ s l : ℝ, 0 < l → |s|+l ≤ 1 →
          (W (s+l)-W (s-l))/(2*l) ≤ 1/Real.sqrt (l^2+k^2*(1+s^2))) ∧
        m = ∫ l : ℝ in 0..1, l*(W l-W (-l))}
      (Real.sqrt (1+k^2)-k^2*Real.log ((1+Real.sqrt (1+k^2))/k)) := by
  constructor
  · let W := fun x : ℝ => x/Real.sqrt (k^2+x^2)
    have hc : Continuous W := continuous_iff_continuousAt.mpr fun x =>
      (needle_kernel_deriv hk x).continuousAt
    refine ⟨W, hc, fun s l hl hs => needle_optimal_kernel_secant k s l hk hk' hl hs, ?_⟩
    rw [← needle_kernel_mass_exact hk]
    apply intervalIntegral.integral_congr
    intro x _
    have hn : (-x)^2 = x^2 := by ring
    simp only [W, hn]
    ring
  · rintro _ ⟨W,hW,hcap,rfl⟩
    have hc : Continuous (fun x : ℝ => x*(W x-W (-x))) :=
      continuous_id.mul (hW.sub (hW.comp continuous_neg))
    rw [← needle_kernel_mass_exact hk]
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hc.intervalIntegrable (μ := volume) 0 1)
      ((needle_mass_integrand_cont hk).intervalIntegrable (μ := volume) 0 1)
    intro l hl
    rcases eq_or_lt_of_le hl.1 with he | hp
    · subst l
      simp
    · have h : (W l-W (-l))/(2*l) ≤ 1/Real.sqrt (k^2+l^2) := by
        simpa [add_comm (l^2) (k^2)] using hcap 0 l hp (by simpa using hl.2)
      have hd := (div_le_iff₀ (by positivity : 0 < 2*l)).mp h
      calc
        _ ≤ l*((1/Real.sqrt (k^2+l^2))*(2*l)) := mul_le_mul_of_nonneg_left hd hp.le
        _ = _ := by ring

def needleRectangle (e t : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ e*(1-t)/2 ∧ |p.2| ≤ e*t/2}

theorem needle_farthest_transverse {e a b : ℝ} (he : 0 ≤ e)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IsGreatest {v : ℝ | ∃ p ∈ needleRectangle e a, ∃ q ∈ needleRectangle e b,
      v = (p.1-q.1)^2+(p.2-q.2)^2} (e^2/2*(1+(a+b-1)^2)) := by
  let X := fun t : ℝ => e*(1-t)/2
  let Y := fun t : ℝ => e*t/2
  have hX (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ X t :=
    div_nonneg (mul_nonneg he (sub_nonneg.mpr ht.2)) (by norm_num)
  have hY (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ Y t :=
    div_nonneg (mul_nonneg he ht.1) (by norm_num)
  have hv : (X a+X b)^2+(Y a+Y b)^2 = e^2/2*(1+(a+b-1)^2) := by
    dsimp [X,Y]
    ring
  have hd {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      (x-y)^2 ≤ (A+B)^2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (x-y)) ((abs_sub x y).trans (add_le_add hx hy)) 2
  constructor
  · refine ⟨(X a,Y a), ?_, (-X b,-Y b), ?_, ?_⟩
    · change |X a| ≤ X a ∧ |Y a| ≤ Y a
      simp [abs_of_nonneg (hX a ha), abs_of_nonneg (hY a ha)]
    · change |-X b| ≤ X b ∧ |-Y b| ≤ Y b
      simp [abs_of_nonneg (hX b hb), abs_of_nonneg (hY b hb)]
    · change _ = (X a-(-X b))^2+(Y a-(-Y b))^2
      simpa only [sub_neg_eq_add] using hv.symm
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [← hv]
    exact add_le_add (hd hp.1 hq.1) (hd hp.2 hq.2)

theorem needle_interval_cap_iff {e a b J : ℝ} (he : 0 ≤ e)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a < b) (hJ : 0 ≤ J) :
    (∀ p ∈ needleRectangle e a, ∀ q ∈ needleRectangle e b,
      Real.sqrt ((b-a)^2+((p.1-q.1)^2+(p.2-q.2)^2))*J ≤ b-a) ↔
    J ≤ (b-a)/Real.sqrt ((b-a)^2+e^2/2*(1+(a+b-1)^2)) := by
  have hg := needle_farthest_transverse he ha hb
  have hR : 0 < Real.sqrt ((b-a)^2+e^2/2*(1+(a+b-1)^2)) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity))
  rw [le_div_iff₀ hR, mul_comm J]
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,heq⟩ := hg.1
    rw [heq]
    exact h p hp q hq
  · intro h p hp q hq
    have hdist : (p.1-q.1)^2+(p.2-q.2)^2 ≤ e^2/2*(1+(a+b-1)^2) :=
      hg.2 ⟨p,hp,q,hq,rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (add_le_add (le_refl ((b-a)^2)) hdist)) hJ).trans h

theorem needle_horizontal_load_cap {k s : ℝ} (hk : 0 < k) (hk' : k^2 ≤ 2) :
    Real.sqrt (k^2*(1+s^2))*(k^2/(Real.sqrt (k^2+s^2))^3) ≤ 1 := by
  let R := Real.sqrt (k^2+s^2)
  let H := Real.sqrt (k^2*(1+s^2))
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRs : R^2 = k^2+s^2 := Real.sq_sqrt (by positivity)
  have hHs : H^2 = k^2*(1+s^2) := Real.sq_sqrt (by positivity)
  have hh : (H*k^2)^2 ≤ (R^3)^2 := calc
    _ = k^6*(1+s^2) := by rw [mul_pow,hHs]; ring
    _ ≤ (k^2+s^2)^3 := by
      nlinarith only [mul_nonneg (by positivity : 0 ≤ k^4*s^2)
        (by linarith only [hk'] : 0 ≤ 3-k^2),
        mul_nonneg (sq_nonneg k) (pow_nonneg (sq_nonneg s) 2), pow_nonneg (sq_nonneg s) 3]
    _ = _ := by rw [← hRs]; ring
  change H*(k^2/R^3) ≤ 1
  rw [← mul_div_assoc, div_le_one (pow_pos hR 3)]
  by_contra! h
  have hm := mul_self_lt_mul_self (pow_pos hR 3).le h
  nlinarith only [hh,hm]

theorem needle_strict_mass_budget {k : ℝ} (hk : 0 < k) :
    Real.sqrt (1+k^2)*(∫ x : ℝ in 0..1, 2*x^2/Real.sqrt (k^2+x^2)) ≤
      1-(k^2/(1+k^2))/4 := by
  let D := Real.sqrt (1+k^2)
  let C := k^2/(1+k^2)
  have hDsq : D^2 = 1+k^2 := Real.sq_sqrt (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : C*(1+k^2) = k^2 := div_mul_cancel₀ _ (by positivity)
  have hpoint (x : ℝ) (hx : x ∈ Icc 0 1) :
      D*(2*x^2/Real.sqrt (k^2+x^2)) ≤ 2*x-C*(x-x^3) := by
    let R := Real.sqrt (k^2+x^2)
    let q := D*x/R
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
    have hq : q*R = D*x := div_mul_cancel₀ _ hR.ne'
    have hqs : (1-q^2)*R^2 = k^2*(1-x^2) := by
      linear_combination hR2 - (q*R+D*x)*hq - x^2*hDsq
    have hnx : 0 ≤ 1-x^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith only [hx.1])]
    have hnr : R^2 ≤ 1+k^2 := by linarith only [hR2,hnx]
    have hm : (C*(1-x^2))*R^2 ≤ (1-q^2)*R^2 := calc
      _ ≤ (C*(1-x^2))*(1+k^2) := mul_le_mul_of_nonneg_left hnr (mul_nonneg hC hnx)
      _ = k^2*(1-x^2) := by linear_combination (1-x^2)*hc
      _ = _ := hqs.symm
    have hP : C*(1-x^2) ≤ 1-q^2 := by
      by_contra! h
      exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right h (sq_pos_of_pos hR))
    change D*(2*x^2/R) ≤ _
    rw [show D*(2*x^2/R) = 2*x*q by dsimp only [q]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left hP hx.1, mul_nonneg hx.1 (sq_nonneg (1-q))]
  have hg : Continuous (fun x : ℝ => 2*x-C*(x-x^3)) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (((continuous_const : Continuous (fun _ : ℝ => D)).mul
      (needle_mass_integrand_cont hk)).intervalIntegrable (μ := volume) 0 1)
    (hg.intervalIntegrable (μ := volume) 0 1) hpoint
  have hval : (∫ x : ℝ in 0..1, 2*x-C*(x-x^3)) = 1-C/4 := calc
    _ = ∫ x : ℝ in 0..1, 2*x^1-C*(x^1-x^3) := by simp
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow] <;>
        norm_num <;> ring
  change (∫ x : ℝ in 0..1, D*(2*x^2/Real.sqrt (k^2+x^2))) ≤
    (∫ x : ℝ in 0..1, 2*x-C*(x-x^3)) at hle
  rwa [intervalIntegral.integral_const_mul, hval] at hle
```
