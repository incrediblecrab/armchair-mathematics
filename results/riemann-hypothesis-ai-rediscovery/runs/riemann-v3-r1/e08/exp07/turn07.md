```lean
open Metric Set Filter
open scoped ComplexConjugate Topology BigOperators

theorem reciprocal_disk_divide {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (ha : ‖a‖ < 1)
    (hra : ‖a‖ < r) (hfa : f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z, (z-a) * g z = ((r : ℂ)^2 - conj a * z) * f z) ∧
      ∀ z, ‖z‖ = r → ‖g z‖ = r * ‖f z‖ := by
  have ham : a ∈ ball (0 : ℂ) 1 := by simpa [mem_ball] using ha
  have hd : DifferentiableOn ℂ (dslope f a) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ham)).2 hf
  have hs (z : ℂ) : (z-a) * dslope f a z = f z := calc
    _ = f z - f a := sub_smul_dslope f a z
    _ = _ := by rw [hfa, sub_zero]
  let g := fun z : ℂ => ((r : ℂ)^2 - conj a * z) * dslope f a z
  have he (z : ℂ) : (z-a) * g z = ((r : ℂ)^2 - conj a * z) * f z := by
    dsimp only [g]
    rw [← hs z]
    ring
  have hdpol : DifferentiableOn ℂ (fun z : ℂ => (r : ℂ)^2 - conj a * z) (ball 0 1) := by
    fun_prop
  refine ⟨g, hdpol.mul hd, he, ?_⟩
  intro z hz
  have hza : z ≠ a := by rintro rfl; linarith
  have hrr : (r : ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hz, Complex.ofReal_pow]
  have hfac : (r : ℂ)^2 - conj a * z = z * conj (z-a) := by
    rw [hrr, map_sub]
    ring
  have h := congrArg (fun v : ℂ => ‖v‖) (he z)
  simp only [hfac, norm_mul, Complex.norm_conj, hz] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza))
    (h.trans (by ring : r * ‖z-a‖ * ‖f z‖ = ‖z-a‖ * (r * ‖f z‖)))

theorem reciprocal_disk_product (T : Finset ℂ) {r M : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < r ∧ f a = 0)
    (hM : ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ * (∏ a ∈ T, ‖(r : ℂ)^2 - conj a * z‖) ≤
      M * (∏ a ∈ T, r * ‖z-a‖) := by
  classical
  induction T using Finset.induction_on generalizing f M with
  | empty =>
    have hsub : closure (ball (0 : ℂ) r) ⊆ ball 0 1 := by
      intro w hw
      have hc := (closure_minimal ball_subset_closedBall isClosed_closedBall) hw
      exact mem_ball.mpr ((mem_closedBall.mp hc).trans_lt hr1)
    have hdc : DiffContOnCl ℂ f (ball 0 r) :=
      ⟨hf.mono (subset_closure.trans hsub), hf.continuousOn.mono hsub⟩
    have hfr (w : ℂ) (hw : w ∈ frontier (ball (0 : ℂ) r)) : ‖f w‖ ≤ M := by
      have hw' : w ∈ sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
      exact hM w (by simpa using mem_sphere.mp hw')
    have hzc : z ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball _ hr.ne']
      simpa [mem_closedBall] using hz
    simpa using Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc hfr hzc
  | @insert a T ha ih =>
    obtain ⟨har, hfa⟩ := hT a (Finset.mem_insert_self _ _)
    obtain ⟨g, hgd, he, hgR⟩ := reciprocal_disk_divide hf (har.trans hr1) har hfa
    have hgT (b : ℂ) (hb : b ∈ T) : ‖b‖ < r ∧ g b = 0 := by
      obtain ⟨hbr, hfb⟩ := hT b (Finset.mem_insert_of_mem hb)
      have hba : b ≠ a := by rintro rfl; exact ha hb
      have h := he b
      rw [hfb, mul_zero] at h
      exact ⟨hbr, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hba)⟩
    have hh := ih (f := g) (M := r*M) hgd hgT
      (fun w hw => (hgR w hw).trans_le (mul_le_mul_of_nonneg_left (hM w hw) hr.le))
    have h := congrArg (fun v : ℂ => ‖v‖) (he z)
    simp only [norm_mul] at h
    simp only [Finset.prod_insert ha]
    calc
      _ = ‖z-a‖ * (‖g z‖ * ∏ b ∈ T, ‖(r : ℂ)^2 - conj b * z‖) := by
        rw [← mul_assoc, mul_comm ‖f z‖ _, ← h, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = _ := by ring

theorem reciprocal_unit_product (T : Finset ℂ) {M : ℝ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < 1 ∧ f a = 0)
    (hM : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ * (∏ a ∈ T, ‖1 - conj a * z‖) ≤ M * (∏ a ∈ T, ‖z-a‖) := by
  classical
  let L (r : ℝ) := ‖f z‖ * (∏ a ∈ T, ‖(r : ℂ)^2 - conj a * z‖)
  let R (r : ℝ) := M * (∏ a ∈ T, r * ‖z-a‖)
  have hL : Continuous L := by dsimp only [L]; fun_prop
  have hR : Continuous R := by dsimp only [R]; fun_prop
  have hev (t : ℝ) (ht : t < 1) : ∀ᶠ r in 𝓝[<] (1 : ℝ), t < r :=
    (eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds
  have hrad (S : Finset ℂ) (hS : ∀ a ∈ S, ‖a‖ < 1) :
      ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ a ∈ S, ‖a‖ < r := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      filter_upwards [hev ‖a‖ (hS a (Finset.mem_insert_self _ _)),
        ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))] with r har hSr
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact har
      · exact hSr b hb
  have hur : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have hh : ∀ᶠ r in 𝓝[<] (1 : ℝ), L r ≤ R r := by
    filter_upwards [hur, hev ‖z‖ hz, hrad T (fun a ha => (hT a ha).1)] with r hr hzr har
    exact reciprocal_disk_product T ((norm_nonneg z).trans_lt hzr) hr hf
      (fun a ha => ⟨har a ha, (hT a ha).2⟩)
      (fun w hw => hM w (hw.trans_lt hr)) hzr.le
  have h : L 1 ≤ R 1 := le_of_tendsto_of_tendsto
    (hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hh
  simpa [L, R] using h

theorem reciprocal_interpolant_gap (T : Finset ℂ) {M : ℝ} {F Q : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hQ : DifferentiableOn ℂ Q (ball 0 1))
    (hT : ∀ a ∈ T, ‖a‖ < 1 ∧ Q a * F a = 1)
    (hFM : ∀ w : ℂ, ‖w‖ < 1 → ‖(1-w) * F w‖ ≤ 4)
    (hQM : ∀ w : ℂ, ‖w‖ < 1 → ‖Q w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ < 1) (hzF : F z = 0) :
    ‖1-z‖ * (∏ a ∈ T, ‖1 - conj a * z‖) ≤ (2+4*M) * (∏ a ∈ T, ‖z-a‖) := by
  let G (w : ℂ) := (1-w) * (1 - Q w * F w)
  have hd : DifferentiableOn ℂ G (ball 0 1) := by dsimp only [G]; fun_prop
  have hb (w : ℂ) (hw : ‖w‖ < 1) : ‖G w‖ ≤ 2+4*M := calc
    _ = ‖(1-w) - ((1-w)*F w)*Q w‖ := by dsimp only [G]; congr 1; ring
    _ ≤ ‖1-w‖ + ‖((1-w)*F w)*Q w‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      have h₁ := norm_sub_le (1 : ℂ) w
      rw [norm_one] at h₁
      have h₂ := mul_le_mul (hFM w hw) (hQM w hw) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      linarith
  have h := reciprocal_unit_product T hd
    (fun a ha => ⟨(hT a ha).1, by simp [G, (hT a ha).2]⟩) hb hz
  simpa [G, hzF] using h

theorem reciprocal_even_cayley_ratio {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ((1 - s⁻¹) - (1 - t⁻¹)) / (1 - (1 - t⁻¹) * (1 - s⁻¹)) =
      (s - t) / (s + t - 1) := by
  have hn : (1 - s⁻¹) - (1 - t⁻¹) = (s-t)/(s*t) := by
    field_simp [hs, ht] <;> ring
  have hd : 1 - (1 - t⁻¹) * (1 - s⁻¹) = (s+t-1)/(s*t) := by
    field_simp [hs, ht] <;> ring
  rw [hn, hd, div_div_div_comm, div_self (mul_ne_zero hs ht), div_one]

theorem reciprocal_even_norm_step {s : ℂ} {j : ℝ}
    (hl : 1/2 < s.re) (hu : s.re ≤ 1) (hj : 1 ≤ j) :
    ‖(s - ((2*j : ℝ) : ℂ)) / (s + ((2*j : ℝ) : ℂ) - 1)‖ ≤
      1 - (s.re-1/2)/(j+1+s.im^2) := by
  let v := (s - ((2*j : ℝ) : ℂ)) / (s + ((2*j : ℝ) : ℂ) - 1)
  let D := (2*j+s.re-1)^2 + s.im^2
  have ht : 0 < 2*j+s.re-1 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < j+1+s.im^2 := by linarith [sq_nonneg s.im]
  have hbound : D ≤ (4*j-1)*(j+1+s.im^2) := by
    have hs := pow_le_pow_left₀ ht.le (show 2*j+s.re-1 ≤ 2*j by linarith) 2
    dsimp only [D]
    nlinarith only [hj, hs, mul_nonneg (show 0 ≤ 4*j-2 by linarith) (sq_nonneg s.im)]
  have he : ‖v‖^2 = ((2*j-s.re)^2 + s.im^2) / D := by
    dsimp only [v, D]
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      sub_zero, add_zero]
    congr 1 <;> ring
  have hsq : ‖v‖^2 ≤ 1 - 2*(s.re-1/2)/(j+1+s.im^2) := calc
    _ = 1 - (4*j-1)*(2*s.re-1)/D := by
      rw [he]
      field_simp [hD.ne']
      dsimp only [D]
      ring
    _ ≤ _ := by
      apply sub_le_sub_left
      apply (div_le_div_iff₀ hK hD).2
      nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*s.re-1 by linarith)]
  change ‖v‖ ≤ _
  calc
    ‖v‖ ≤ (1+‖v‖^2)/2 := by nlinarith only [sq_nonneg (‖v‖-1)]
    _ ≤ (1+(1-2*(s.re-1/2)/(j+1+s.im^2)))/2 :=
      div_le_div_of_nonneg_right (add_le_add_left hsq 1) (by norm_num)
    _ = _ := by ring

theorem reciprocal_even_blaschke_decay {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 1)
    (N : ℕ) :
    (∏ j ∈ Finset.range N,
      ‖(s - ((2*((j:ℝ)+1) : ℝ) : ℂ)) / (s + ((2*((j:ℝ)+1) : ℝ) : ℂ) - 1)‖) ≤
      Real.exp ((s.re-1/2) * (Real.log (2+s.im^2) - Real.log (2+s.im^2+N))) := by
  let K := 2+s.im^2
  let p := s.re-1/2
  have hp : 0 ≤ p := sub_nonneg.mpr hl.le
  let q (j : ℕ) := ‖(s - ((2*((j:ℝ)+1) : ℝ) : ℂ)) /
    (s + ((2*((j:ℝ)+1) : ℝ) : ℂ) - 1)‖
  change (∏ j ∈ Finset.range N, q j) ≤ Real.exp (p * (Real.log K - Real.log (K+N)))
  induction N with
  | zero => simp
  | succ n ih =>
    let X := K + (n : ℝ)
    have hX : 0 < X := by dsimp only [X, K]; positivity
    have hX1 : 0 < X+1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hX1 hX)
    rw [Real.log_div hX1.ne' hX.ne',
      show (X+1)/X-1 = 1/X by field_simp [hX.ne'] <;> ring] at hlog
    have hstep : q n ≤ 1-p/X := by
      have hh := reciprocal_even_norm_step (j := (n:ℝ)+1) hl hu
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simpa only [q, p, X, K, show (n:ℝ)+1+1+s.im^2 = 2+s.im^2+n by ring] using hh
    have hnext : q n ≤ Real.exp (p * (Real.log X - Real.log (X+1))) := calc
      _ ≤ 1-p/X := hstep
      _ ≤ Real.exp (-(p/X)) := by linarith only [Real.add_one_le_exp (-(p/X))]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          -(p/X) = -(p*(1/X)) := by ring
          _ ≤ -(p*(Real.log (X+1)-Real.log X)) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hlog hp)
          _ = _ := by ring
    have hx : K + ((n+1 : ℕ) : ℝ) = X+1 := by
      simp only [Nat.cast_add_one, X]
      ring
    rw [Finset.prod_range_succ]
    refine (mul_le_mul ih hnext (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, hx]
    change Real.exp (p*(Real.log K-Real.log X)+p*(Real.log X-Real.log (X+1))) = _
    congr 1 <;> ring

theorem reciprocal_even_zero_growth {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 1)
    (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hgap : ‖s⁻¹‖ ≤ (2+4*M) * ∏ j ∈ Finset.range N,
      ‖(s - ((2*((j:ℝ)+1) : ℝ) : ℂ)) / (s + ((2*((j:ℝ)+1) : ℝ) : ℂ) - 1)‖) :
    ‖s⁻¹‖ * ((2+s.im^2+(N:ℝ))/(2+s.im^2)) ^ (s.re-1/2) ≤ 2+4*M := by
  let K := 2+s.im^2
  let p := s.re-1/2
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKN : 0 < K+(N:ℝ) := add_pos_of_pos_of_nonneg hK (Nat.cast_nonneg _)
  have hh : ‖s⁻¹‖ ≤ (2+4*M) * Real.exp (p*(Real.log K - Real.log (K+N))) :=
    hgap.trans (mul_le_mul_of_nonneg_left (reciprocal_even_blaschke_decay hl hu N) (by positivity))
  change ‖s⁻¹‖ * ((K+N)/K)^p ≤ _
  rw [Real.rpow_def_of_pos (div_pos hKN hK), Real.log_div hKN.ne' hK.ne']
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, show p*(Real.log K-Real.log (K+N)) +
    (Real.log (K+N)-Real.log K)*p = 0 by ring, Real.exp_zero, mul_one]

noncomputable def reciprocalEvenNode (j : ℕ) : ℂ :=
  ((1 - (2*((j:ℝ)+1))⁻¹ : ℝ) : ℂ)

theorem reciprocal_even_interpolation_growth {F Q : ℂ → ℂ} {M : ℝ} (N : ℕ)
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hQ : DifferentiableOn ℂ Q (ball 0 1))
    (hfit : ∀ j < N, Q (reciprocalEvenNode j) * F (reciprocalEvenNode j) = 1)
    (hFM : ∀ w : ℂ, ‖w‖ < 1 → ‖(1-w)*F w‖ ≤ 4)
    (hQM : ∀ w : ℂ, ‖w‖ < 1 → ‖Q w‖ ≤ M)
    {s : ℂ} (hl : 1/2 < s.re) (hu : s.re ≤ 1) (hzF : F (1-s⁻¹) = 0) :
    ‖s⁻¹‖ * ((2+s.im^2+(N:ℝ))/(2+s.im^2)) ^ (s.re-1/2) ≤ 2+4*M := by
  classical
  let t (j : ℕ) := 2*((j:ℝ)+1)
  have ht (j : ℕ) : 1 < t j := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htp (j : ℕ) : 0 < t j := by linarith only [ht j]
  have htc (j : ℕ) : (t j : ℂ) ≠ 0 := by exact_mod_cast (htp j).ne'
  have ha (j : ℕ) : ‖reciprocalEvenNode j‖ < 1 := by
    have hlt : (t j)⁻¹ < 1 := by rw [← one_div, div_lt_one (htp j)]; exact ht j
    have hp := inv_pos.mpr (htp j)
    change ‖((1 - (t j)⁻¹ : ℝ) : ℂ)‖ < 1
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlt.le)] using
      (show 1-(t j)⁻¹ < 1 by linarith only [hp])
  have hi : Function.Injective reciprocalEvenNode := by
    intro i j hij
    have h : 1 - (t i)⁻¹ = 1 - (t j)⁻¹ := Complex.ofReal_injective hij
    have he := congrArg (fun r : ℝ => r⁻¹) (show (t i)⁻¹ = (t j)⁻¹ by linarith only [h])
    simp only [inv_inv] at he
    dsimp only [t] at he
    exact_mod_cast (show (i:ℝ) = (j:ℝ) by linarith only [he])
  let e : ℕ ↪ ℂ := ⟨reciprocalEvenNode, hi⟩
  let T := (Finset.range N).map e
  have hT (b : ℂ) (hb : b ∈ T) : ‖b‖ < 1 ∧ Q b * F b = 1 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact ⟨ha j, hfit j (Finset.mem_range.mp hj)⟩
  let z := 1-s⁻¹
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  have hz : ‖z‖ < 1 := by
    rw [show z = (s-1)/s by dsimp only [z]; field_simp [hs] <;> ring, norm_div,
      div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  let d (j : ℕ) := ‖1-conj (reciprocalEvenNode j)*z‖
  have hd (j : ℕ) : 0 < d j := by
    apply norm_pos_iff.mpr
    intro h
    have hlt : ‖conj (reciprocalEvenNode j)*z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)).trans_lt (by simpa using ha j)
    rw [← sub_eq_zero.mp h, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  have hy (j : ℕ) : ‖z-reciprocalEvenNode j‖ / d j =
      ‖(s-(t j : ℂ))/(s+(t j : ℂ)-1)‖ := by
    change ‖z - ((1-(t j)⁻¹ : ℝ) : ℂ)‖ / ‖1-conj ((1-(t j)⁻¹ : ℝ) : ℂ)*z‖ = _
    rw [← norm_div, Complex.conj_ofReal]
    apply congrArg (fun v : ℂ => ‖v‖)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv] using
      (reciprocal_even_cayley_ratio hs (htc j))
  have hg := reciprocal_interpolant_gap T hF hQ hT hFM hQM hz hzF
  simp only [T, Finset.prod_map] at hg
  change ‖1-z‖ * (∏ j ∈ Finset.range N, d j) ≤
    (2+4*M) * (∏ j ∈ Finset.range N, ‖z-reciprocalEvenNode j‖) at hg
  have hdiv : ‖1-z‖ ≤ (2+4*M) * ((∏ j ∈ Finset.range N, ‖z-reciprocalEvenNode j‖) /
      (∏ j ∈ Finset.range N, d j)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Finset.prod_pos (fun j _ => hd j))).mpr hg
  have hM : 0 ≤ M := (norm_nonneg (Q 0)).trans (hQM 0 (by norm_num))
  apply reciprocal_even_zero_growth hl hu N hM
  simpa only [← Finset.prod_div_distrib, hy, show 1-z = s⁻¹ by dsimp only [z]; ring] using hdiv
```
