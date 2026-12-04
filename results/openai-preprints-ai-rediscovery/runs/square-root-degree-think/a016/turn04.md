```lean
namespace AffineChartThinning

private def live {ι : Type*} (D S : Finset ι) : Prop :=
  ∀ j ∈ D, j ∉ S

private noncomputable def piece {ι : Type*} (D S : Finset ι)
    (r : ℝ) (x : Cube ι) : ℝ := by
  classical
  exact if live D S then r * character S x else 0

private theorem piece_on {ι : Type*} {D S : Finset ι} (h : live D S)
    (r : ℝ) (x : Cube ι) : piece D S r x = r * character S x := by
  simp only [piece, if_pos h]

private theorem piece_off {ι : Type*} {D S : Finset ι} (h : ¬ live D S)
    (r : ℝ) (x : Cube ι) : piece D S r x = 0 := by
  simp only [piece, if_neg h]

private theorem live_insert {ι : Type*} [DecidableEq ι] {i : ι} {D S : Finset ι} :
    live (insert i D) S ↔ i ∉ S ∧ live D S := by
  simp only [live, Finset.forall_mem_insert]

private theorem piece_pair {ι : Type*} [DecidableEq ι] (D S : Finset ι)
    (i : ι) (r : ℝ) (x : Cube ι) :
    piece (insert i D) S r x + piece (insert i D) S r x =
      piece D S r x + piece D S r (cutToggle i x) := by
  by_cases h : live D S
  · by_cases hi : i ∈ S
    · have hn : ¬ live (insert i D) S := fun k => (live_insert.mp k).1 hi
      simp only [piece_off hn, piece_on h, cut_toggle_char, if_pos hi] <;> ring
    · have hk : live (insert i D) S := live_insert.mpr ⟨hi, h⟩
      simp only [piece_on hk, piece_on h, cut_toggle_char, if_neg hi, one_mul]
  · have hn : ¬ live (insert i D) S := fun k => h (live_insert.mp k).2
    simp only [piece_off hn, piece_off h]

private noncomputable def trimmed {ι κ : Type*} [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (x : Cube ι) : ℝ :=
  m + ∑ a, piece D (s a) (c a) x

private theorem trim_pair {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (D : Finset ι) (i : ι) (x : Cube ι) :
    trimmed s c m (insert i D) x =
      (trimmed s c m D x + trimmed s c m D (cutToggle i x)) / 2 := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ => piece_pair D (s a) i (c a) x)
  simp only [Finset.sum_add_distrib] at he
  unfold trimmed
  linarith only [he]

private theorem trim_jensen {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (c : κ → ℝ) (m : ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ u v : ℝ, φ ((u+v)/2) + φ ((u+v)/2) ≤ φ u + φ v)
    (D : Finset ι) :
    average (fun x => φ (trimmed s c m D x)) ≤
      average (fun x => φ (trimmed s c m ∅ x)) := by
  induction D using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i D _ ih =>
    let F (x : Cube ι) := φ (trimmed s c m D x)
    let G (x : Cube ι) := φ (trimmed s c m (insert i D) x)
    have pt (x : Cube ι) : G x + G x ≤ F x + F (cutToggle i x) := by
      simpa only [G, F, trim_pair s c m D i x] using
        hφ (trimmed s c m D x) (trimmed s c m D (cutToggle i x))
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => pt x)
    simp only [Finset.sum_add_distrib, (cutToggle i).sum_comp F] at hh
    refine le_trans ?_ ih
    change average G ≤ average F
    unfold average
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hh]

theorem affine_chart_convex_minorant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (hs : ∀ a, (s a).Nonempty) :
    ∃ D : Finset ι, D.card ≤ Fintype.card κ ∧
      ∀ (w : ι → ℝ) (c : κ → ℝ) (m : ℝ) (φ : ℝ → ℝ),
        (∀ u v : ℝ, φ ((u+v)/2) + φ ((u+v)/2) ≤ φ u + φ v) →
        average (fun x : Cube ι => φ (m + ∑ i ∈ Dᶜ, w i * sign (x i))) ≤
          average (fun x : Cube ι => φ (m + (∑ i, w i * sign (x i)) +
            ∑ a, c a * character (s a) x)) := by
  classical
  let pick (a : κ) : ι := Classical.choose (hs a)
  let D := Finset.univ.image pick
  refine ⟨D, ?_, ?_⟩
  · simpa only [D, Finset.card_univ] using
      (Finset.card_image_le : (Finset.univ.image pick).card ≤ (Finset.univ : Finset κ).card)
  intro w c m φ hφ
  let masks : ι ⊕ κ → Finset ι := Sum.elim (fun i => {i}) s
  let weights : ι ⊕ κ → ℝ := Sum.elim w c
  have hit (a : κ) : ¬ live D (s a) := by
    intro h
    have hp : pick a ∈ D := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact h (pick a) hp (Classical.choose_spec (hs a))
  have keep (i : ι) : live D ({i} : Finset ι) ↔ i ∉ D := by
    constructor
    · exact fun h hi => h i hi (Finset.mem_singleton_self i)
    · intro hi j hj hji
      exact hi ((Finset.mem_singleton.mp hji) ▸ hj)
  have outside (g : ι → ℝ) :
      (∑ i, if i ∉ D then g i else 0) = ∑ i ∈ Dᶜ, g i := by
    have he : Finset.univ.filter (fun i : ι => i ∉ D) = Dᶜ := by ext; simp
    rw [← he, Finset.sum_filter]
  have single (i : ι) (x : Cube ι) : character {i} x = sign (x i) := by
    simp [character]
  have leftTerm (i : ι) (x : Cube ι) : piece D {i} (w i) x =
      if i ∉ D then w i * sign (x i) else 0 := by
    by_cases h : i ∉ D
    · rw [if_pos h, piece_on ((keep i).mpr h), single]
    · rw [if_neg h, piece_off (fun k => h ((keep i).mp k))]
  have rightTerm (a : κ) (x : Cube ι) : piece D (s a) (c a) x = 0 :=
    piece_off (hit a) _ _
  have clean (x : Cube ι) : trimmed masks weights m D x =
      m + ∑ i ∈ Dᶜ, w i * sign (x i) := by
    unfold trimmed
    rw [Fintype.sum_sum_type]
    change m + ((∑ i : ι, piece D {i} (w i) x) +
      ∑ a : κ, piece D (s a) (c a) x) = _
    simp only [leftTerm, rightTerm, Finset.sum_const_zero, add_zero]
    exact congrArg (m + ·) (outside (fun i => w i * sign (x i)))
  have full (x : Cube ι) : trimmed masks weights m ∅ x =
      m + (∑ i, w i * sign (x i)) + ∑ a, c a * character (s a) x := by
    have emptyTerm (S : Finset ι) (r : ℝ) : piece ∅ S r x = r * character S x :=
      piece_on (by simp [live]) r x
    unfold trimmed
    rw [Fintype.sum_sum_type]
    change m + ((∑ i : ι, piece ∅ {i} (w i) x) +
      ∑ a : κ, piece ∅ (s a) (c a) x) = _
    simp only [emptyTerm, single, add_assoc]
  simpa only [clean, full] using trim_jensen masks weights m φ hφ D

private theorem rad_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (o : ι → Bool) (t : ℝ) :
    average (fun x : Cube ι => Real.exp (t * ∑ i ∈ R, sign (o i) * sign (x i))) =
      (Real.cosh t)^R.card := by
  induction R using Finset.induction_on with
  | empty => simp [average]
  | @insert i R hi ih =>
    let F (x : Cube ι) := Real.exp (t * ∑ j ∈ R, sign (o j) * sign (x j))
    let G (x : Cube ι) := Real.exp (t * (sign (o i) * sign (x i))) * F x
    have fixed (x : Cube ι) : F (cutToggle i x) = F x := by
      apply congrArg (fun z : ℝ => Real.exp (t*z))
      apply Finset.sum_congr rfl
      intro j hj
      have hij : i ≠ j := by rintro rfl; exact hi hj
      simp [cutToggle, hij]
    have pair (x : Cube ι) : G x + G (cutToggle i x) = (2 * Real.cosh t) * F x := by
      dsimp only [G]
      rw [fixed, ← add_mul]
      apply congrArg (· * F x)
      cases h : o i <;> cases b : x i <;>
        simp [cutToggle, sign, h, b, Real.cosh_eq] <;> ring
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
    rw [Finset.sum_add_distrib, (cutToggle i).sum_comp G, ← Finset.mul_sum] at hh
    have ha : average G = Real.cosh t * average F := by
      unfold average
      linear_combination ((Fintype.card (Cube ι) : ℝ)⁻¹ / 2) * hh
    have hF : average F = (Real.cosh t)^R.card := ih
    calc
      _ = average G := by
        apply congrArg average
        funext x
        simp only [Finset.sum_insert hi, mul_add, Real.exp_add, G, F]
      _ = _ := by rw [ha, hF, Finset.card_insert_of_notMem hi, pow_succ]; ring

private theorem exp_mid (t u v : ℝ) :
    Real.exp (t*((u+v)/2)) + Real.exp (t*((u+v)/2)) ≤
      Real.exp (t*u) + Real.exp (t*v) := by
  have cross : Real.exp (t*((u+v)/2)) = Real.exp (t*u/2) * Real.exp (t*v/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have diag (z : ℝ) : Real.exp (t*z) = Real.exp (t*z/2) * Real.exp (t*z/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cross, diag u, diag v]
  nlinarith only [sq_nonneg (Real.exp (t*u/2) - Real.exp (t*v/2))]

theorem chart_mgf_minorant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (s : κ → Finset ι) (hs : ∀ a, (s a).Nonempty) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ Fintype.card ι ≤ r + Fintype.card κ ∧
      ∀ (o : ι → Bool) (c : κ → ℝ) (m t : ℝ),
        Real.exp (t*m) * (Real.cosh t)^r ≤
          average (fun x : Cube ι => Real.exp (t * (m +
            (∑ i, sign (o i) * sign (x i)) + ∑ a, c a * character (s a) x))) := by
  obtain ⟨D, hd, htest⟩ := affine_chart_convex_minorant s hs
  refine ⟨(Dᶜ).card, Finset.card_le_univ _, ?_, ?_⟩
  · have hc : D.card + (Dᶜ).card = Fintype.card ι := by
      simpa using Finset.sum_add_sum_compl D (fun _ => (1 : ℕ))
    omega
  · intro o c m t
    calc
      _ = average (fun x : Cube ι => Real.exp
            (t * (m + ∑ i ∈ Dᶜ, sign (o i) * sign (x i)))) := by
        simp only [mul_add, Real.exp_add]
        rw [cut_avg_scale, rad_mgf]
      _ ≤ _ := htest (fun i => sign (o i)) c m (fun z => Real.exp (t*z)) (exp_mid t)

private theorem full_mgf (n : ℕ) (t : ℝ) :
    average (fun x => Real.exp (t * acL n x)) = (Real.cosh t)^n := by
  simpa [acL, character, sign] using
    rad_mgf (Finset.univ : Finset (Fin n)) (fun _ => false) t

theorem one_color_entropy_bound {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ) (r : κ → ℕ)
    (hp : ∀ b, 0 ≤ p b) (hμ : 0 < ∑ b, p b) (hr : ∀ b, r b ≤ n)
    (hc : ∀ x, ∑ b, p b * q b x =
      if f x = 1 then (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ else 0)
    (hm : ∀ b t, Real.exp (t * ∑ x, q b x * acL n x) * (Real.cosh t)^(r b) ≤
      ∑ x, q b x * Real.exp (t * acL n x)) (t : ℝ) :
    t * singletonSum f / 2 ≤
      -(∑ b, p b) * Real.log (∑ b, p b) +
        (∑ b, p b * ((n-r b : ℕ) : ℝ)) * Real.log (Real.cosh t) := by
  classical
  let μ := ∑ b, p b
  let u := (Fintype.card (Cube (Fin n)) : ℝ)⁻¹
  let M (b : κ) := ∑ x, q b x * acL n x
  let c (b : κ) : ℝ := ((n-r b : ℕ) : ℝ)
  let h := Real.log (Real.cosh t)
  have hμ' : 0 < μ := hμ
  have combine (g : Cube (Fin n) → ℝ) :
      (∑ b, p b * ∑ x, q b x * g x) =
        ∑ x, (if f x = 1 then u else 0) * g x := by
    calc
      _ = ∑ b, ∑ x, (p b * q b x) * g x := by simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ x, ∑ b, (p b * q b x) * g x := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_mul, hc, u]
  have hLA : singletonSum f = average (fun x => f x * acL n x) := by
    simp only [singletonSum, coeffAvg (inferInstance : Fintype (Cube (Fin n))),
      acL, Finset.mul_sum, cut_avg_sum]
  have hmean : singletonSum f = 2 * ∑ b, p b * M b := by
    unfold M
    rw [combine, hLA]
    have pt (x : Cube (Fin n)) : u * (f x * acL n x) + u * acL n x =
        2 * ((if f x = 1 then u else 0) * acL n x) := by
      rcases hf x with hx | hx <;> rw [hx] <;> norm_num <;> ring
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pt x)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e
    have ez := (acL_moments n).1
    change u * (∑ x, acL n x) = 0 at ez
    change u * (∑ x, f x * acL n x) = _
    linarith only [e, ez]
  have pw (k : ℕ) : Real.exp ((k : ℝ)*h) = (Real.cosh t)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih,
        show Real.exp h = Real.cosh t from Real.exp_log (Real.cosh_pos t), pow_succ]
  let Z (b : κ) := t*M b - c b*h
  have localBound (b : κ) : Real.exp (Z b) * (Real.cosh t)^n ≤
      ∑ x, q b x * Real.exp (t * acL n x) := by
    calc
      _ = Real.exp (t*M b) * (Real.cosh t)^(r b) := by
        rw [← pw n, ← pw (r b), ← Real.exp_add, ← Real.exp_add]
        apply congrArg Real.exp
        simp only [Z, c, Nat.cast_sub (hr b)]
        ring
      _ ≤ _ := hm b t
  have upper : (∑ b, p b * ∑ x, q b x * Real.exp (t * acL n x)) ≤
      (Real.cosh t)^n := by
    rw [combine]
    calc
      _ ≤ ∑ x, u * Real.exp (t * acL n x) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : f x = 1
        · simp [hx]
        · simp only [if_neg hx, zero_mul]
          dsimp [u]
          positivity
      _ = _ := by
        rw [← Finset.mul_sum]
        exact full_mgf n t
  have sumExp : (∑ b, p b * Real.exp (Z b)) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos (Real.cosh_pos t) n)).mp
    rw [one_mul, Finset.sum_mul]
    simp only [mul_assoc]
    exact (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (localBound b) (hp b)).trans upper
  have tangent (b : κ) :
      (p b * M b)*t - (p b*c b)*h + p b*Real.log μ + p b ≤
        (p b * Real.exp (Z b))*μ := by
    have hh := Real.add_one_le_exp (Z b + Real.log μ)
    rw [Real.exp_add, Real.exp_log hμ'] at hh
    have H := mul_le_mul_of_nonneg_left hh (hp b)
    dsimp only [Z] at H ⊢
    linarith only [H]
  have HH := Finset.sum_le_sum (s := Finset.univ) (fun b _ => tangent b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at HH
  have cap := mul_le_mul_of_nonneg_right sumExp hμ'.le
  rw [one_mul] at cap
  rw [hmean]
  change t * (2 * ∑ b, p b * M b) / 2 ≤ -μ * Real.log μ + (∑ b, p b * c b) * h
  change (∑ b, p b * M b)*t - (∑ b, p b*c b)*h + μ*Real.log μ + μ ≤ _ at HH
  linarith only [HH, cap]

private theorem entropy_square (L H D : ℝ) (hD : 0 ≤ D)
    (htest : ∀ t : ℝ, t*L/2 ≤ H + D*Real.log (Real.cosh t)) :
    L^2 ≤ 16*H*D := by
  let A := |L|
  have hA : 0 ≤ A := abs_nonneg L
  have hH : 0 ≤ H := by simpa using htest 0
  have test (t : ℝ) : t*A/2 ≤ H + D*Real.log (Real.cosh t) := by
    rcases le_total 0 L with hl | hl
    · simpa only [A, abs_of_nonneg hl] using htest t
    · simpa only [A, abs_of_nonpos hl, mul_neg, neg_mul, Real.cosh_neg] using htest (-t)
  have slope : A ≤ 2*D := by
    by_contra! hbig
    have hd : 0 < A-2*D := by linarith
    let t := (2*H+2)/(A-2*D)
    have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ec : Real.cosh t ≤ Real.exp t := by
      rw [Real.cosh_eq]
      linarith only [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    have lc : Real.log (Real.cosh t) ≤ t := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos t) ec
    have prod : t*(A-2*D) = 2*H+2 := div_mul_cancel₀ _ hd.ne'
    nlinarith only [test t, mul_le_mul_of_nonneg_left lc hD, prod]
  rcases hD.eq_or_lt with hz | hd
  · have ha : A = 0 := by linarith
    have hl : L = 0 := abs_eq_zero.mp ha
    simp [hl, ← hz]
  · have h2 : 0 < 2*D := by positivity
    let s := A/(2*D)
    have hs : 0 ≤ s := div_nonneg hA h2.le
    have hsA : s*(2*D) = A := div_mul_cancel₀ _ h2.ne'
    have h1 : s ≤ 1 := (div_le_one h2).mpr slope
    have hy : 0 < 1+s := by linarith
    have inv : (1+s)*(1+s)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
    have hlo : s ≤ (1+s)*Real.log (1+s) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
      rw [Real.log_inv] at h
      nlinarith only [inv, mul_le_mul_of_nonneg_left h hy.le]
    have hup : (1+s)*Real.log (Real.cosh (Real.log (1+s))) ≤ s^2/2 := by
      calc
        _ ≤ (1+s)*(Real.cosh (Real.log (1+s))-1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.cosh_pos _)) hy.le
        _ = _ := by
          rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hy]
          nlinarith only [inv]
    have q : s*A ≤ 2*(1+s)*H + D*s^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (test (Real.log (1+s))) hy.le,
        mul_le_mul_of_nonneg_right hlo hA, mul_le_mul_of_nonneg_left hup hD]
    have q' : s*A ≤ 8*H := by
      have eq : (s*(2*D))*s = A*s := congrArg (fun z : ℝ => z*s) hsA
      nlinarith only [q, eq, mul_nonneg (sub_nonneg.mpr h1) hH]
    have sq : A^2 ≤ 16*H*D := by
      have eq : (s*(2*D))*A = A*A := congrArg (fun z : ℝ => z*A) hsA
      nlinarith only [eq, mul_le_mul_of_nonneg_right q' h2.le]
    simpa only [A, sq_abs] using sq

/-- A cover of the positive color suffices: the squared singleton sum is
controlled by its mass times log inverse mass, times its total exponent deficit. -/
theorem one_color_square {κ : Type*} [Fintype κ] (n : ℕ)
    (f : Cube (Fin n) → ℝ) (hf : IsBoolean f)
    (p : κ → ℝ) (q : κ → Cube (Fin n) → ℝ) (r : κ → ℕ)
    (hp : ∀ b, 0 ≤ p b) (hμ : 0 < ∑ b, p b) (hr : ∀ b, r b ≤ n)
    (hc : ∀ x, ∑ b, p b * q b x =
      if f x = 1 then (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ else 0)
    (hm : ∀ b t, Real.exp (t * ∑ x, q b x * acL n x) * (Real.cosh t)^(r b) ≤
      ∑ x, q b x * Real.exp (t * acL n x)) :
    (singletonSum f)^2 ≤ 16 * (-(∑ b, p b) * Real.log (∑ b, p b)) *
      ∑ b, p b * ((n-r b : ℕ) : ℝ) := by
  apply entropy_square
  · exact Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (Nat.cast_nonneg _)
  · exact one_color_entropy_bound n f hf p q r hp hμ hr hc hm

end AffineChartThinning
```
