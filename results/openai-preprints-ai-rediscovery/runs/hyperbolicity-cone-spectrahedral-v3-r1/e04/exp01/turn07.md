```lean
open scoped Topology BigOperators
open Filter Set Matrix

def er_cut {ι : Type} [DecidableEq ι] (i j : ι) (t u v : ℝ) : ι → ℝ :=
  fun l => t - (if l = i then u else 0) - (if l = j then v else 0)

def er_slice {ι : Type} [DecidableEq ι] (p : MvPolynomial ι ℝ)
    (i j : ι) (k : ℕ) (a b c : ℝ) : Prop :=
  ∀ (t u v : ℝ) (s : ℂ),
    Polynomial.aeval s (linePolynomial p (fun _ => 1) (er_cut i j t u v)) =
      (s - (t : ℂ)) ^ k * ((s - (t : ℂ))^2 +
        ((a*u+b*v : ℝ) : ℂ)*(s - (t : ℂ)) + ((c*u*v : ℝ) : ℂ))

theorem er_eval_line {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℂ) :
    Polynomial.aeval s (linePolynomial p e x) =
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => (e i : ℂ)*s - x i) p := by
  change (Polynomial.aeval s).toRingHom ((MvPolynomial.eval₂Hom _ _) p) =
    (MvPolynomial.eval₂Hom _ _) p
  rw [MvPolynomial.map_eval₂Hom]
  apply congrArg (fun h : MvPolynomial ι ℝ →+* ℂ => h p)
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro l
    simp

theorem er_cut_sum {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1) (i j : ι) (t u v : ℝ) :
    (∑ l, er_cut i j t u v l • A l) = t • 1 - u • A i - v • A j := by
  have H (i : ι) (u : ℝ) : (∑ l : ι, (if l = i then u else 0) • A l) = u • A i := by
    rw [Finset.sum_eq_single i] <;> simp_all
  simp only [er_cut, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hI, H]

theorem er_slice_boundary {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t u v : ℝ} (ht : 0 ≤ t) (hle : a*u+b*v ≤ 2*t)
    (he : t^2-(a*u+b*v)*t+c*u*v=0) :
    er_cut i j t u v ∈ hyperbolicityCone p (fun _ => 1) := by
  intro s hs
  rw [h] at hs
  have hc : (t : ℂ)^2 - ((a*u+b*v : ℝ) : ℂ)*(t : ℂ) + ((c*u*v : ℝ) : ℂ) = 0 := by
    exact_mod_cast he
  have hfac : (s - (t : ℂ))^2 + ((a*u+b*v : ℝ) : ℂ)*(s-(t : ℂ)) +
      ((c*u*v : ℝ) : ℂ) = s*(s - ((2*t-(a*u+b*v) : ℝ) : ℂ)) := by
    push_cast at hc ⊢
    linear_combination hc
  rw [hfac] at hs
  rcases mul_eq_zero.mp hs with hh | hh
  · have hh' : s - (t : ℂ) = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hh
    rw [sub_eq_zero.mp hh']
    simpa using ht
  · rcases mul_eq_zero.mp hh with hh | hh
    · simp [hh]
    · rw [sub_eq_zero.mp hh]
      simpa using sub_nonneg.mpr hle

theorem er_slice_axis {ι : Type} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    {t : ℝ} (ht : er_cut i j t 1 0 ∈ hyperbolicityCone p (fun _ => 1)) :
    a ≤ t := by
  have hz : Polynomial.aeval ((t-a : ℝ) : ℂ)
      (linePolynomial p (fun _ => 1) (er_cut i j t 1 0)) = 0 := by
    rw [h]
    push_cast
    ring
  simpa using (ht _ hz).2

theorem er_slice_pencil {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    {p : MvPolynomial ι ℝ} (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ l, x l • A l).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c) :
    (∀ t u v : ℝ, 0 ≤ t → a*u+b*v ≤ 2*t → t^2-(a*u+b*v)*t+c*u*v=0 →
      (t • (1 : Matrix m m ℝ) - u • A i - v • A j).PosSemidef) ∧
    ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A i).PosSemidef → a ≤ t := by
  constructor
  · intro t u v ht hle he
    have H := er_slice_boundary h ht hle he
    rw [hK] at H
    change (∑ l, er_cut i j t u v l • A l).PosSemidef at H
    rwa [er_cut_sum A hI] at H
  · intro t ht
    apply er_slice_axis h
    rw [hK]
    change (∑ l, er_cut i j t 1 0 l • A l).PosSemidef
    rw [er_cut_sum A hI]
    simpa using ht

theorem er_boundary_tangent {a b c n q : ℝ} (ha : 0 < a)
    (hs : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      0 ≤ t*n - u*(a*n) - v*q) :
    q = (b - c/a)*n := by
  have near {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
      ∀ᶠ s in 𝓝 (0 : ℝ), 0 < f s :=
    hf.continuousAt (Ioi_mem_nhds h0)
  let F : ℝ → ℝ := fun s => s*((a*b-c)*n-a*q) + s^2*(c*q)
  have hm : IsLocalMin F 0 := by
    filter_upwards
      [near (f := fun s => a-s*c) (by fun_prop) (by simpa using ha),
       near (f := fun s => 2*(a-s*c) - (a*(1-s*b) + b*(s*(a-s*c))))
         (by fun_prop) (by simp; linarith)] with s h₁ h₂
    have H := hs (a-s*c) (1-s*b) (s*(a-s*c)) h₁.le (by linarith) (by ring)
    change F 0 ≤ F s
    dsimp [F]
    nlinarith only [H]
  have hd : HasDerivAt F ((a*b-c)*n-a*q) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const ((a*b-c)*n-a*q)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c*q))) using 1 <;> simp [F] <;> rfl
  have he := hm.hasDerivAt_eq_zero hd
  field_simp [ha.ne']
  nlinarith only [he]

theorem er_smul_mv {m : Type} [Fintype m] (A : Matrix m m ℝ) (r : ℝ) (z : m → ℝ) :
    (r • A) *ᵥ z = r • (A *ᵥ z) := by
  ext i
  change (r • A i) ⬝ᵥ z = r • (A i ⬝ᵥ z)
  exact smul_dotProduct _ _ _

theorem er_top_quadratic {m : Type} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) {a b c : ℝ} (ha : 0 < a)
    (h : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      (t • (1 : Matrix m m ℝ) - u • A - v • B).PosSemidef)
    (z : m → ℝ) (hz : A *ᵥ z = a • z) :
    z ⬝ᵥ (B *ᵥ z) = (b-c/a)*(z ⬝ᵥ z) := by
  apply er_boundary_tangent ha
  intro t u v ht hle he
  have H := (h t u v ht hle he).dotProduct_mulVec_nonneg z
  simpa only [star_trivial, sub_mulVec, er_smul_mv, one_mulVec, hz,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] using H

theorem er_compress_of_quad {m l : Type} [Fintype m] (A B : Matrix m m ℝ)
    (hB : B.IsSymm) (a r : ℝ)
    (hq : ∀ z : m → ℝ, A *ᵥ z = a • z → z ⬝ᵥ (B *ᵥ z) = r*(z ⬝ᵥ z))
    (U : Matrix m l ℝ) (hU : ∀ j, A *ᵥ U.col j = a • U.col j) :
    Uᵀ * (B * U) = r • (Uᵀ * U) := by
  ext i j
  let z := U.col i
  let w := U.col j
  change z ⬝ᵥ (B *ᵥ w) = r * (z ⬝ᵥ w)
  have hzw : A *ᵥ (z+w) = a • (z+w) := by
    rw [mulVec_add, smul_add, hU i, hU j]
  have hcross : w ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (B *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B w, hB.eq,
      dotProduct_comm]
  have hp := hq (z+w) hzw
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hcross,
    hq z (hU i), hq w (hU j), dotProduct_comm w z] at hp
  linarith

theorem er_slice_compress {ι m l : Type} [Fintype ι] [DecidableEq ι]
    [Fintype m] [DecidableEq m] {p : MvPolynomial ι ℝ}
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ i, x i • A i).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c)
    (ha : 0 < a) (hB : (A j).IsSymm) (U : Matrix m l ℝ)
    (hU : ∀ v, A i *ᵥ U.col v = a • U.col v) :
    Uᵀ * (A j * U) = (b-c/a) • (Uᵀ * U) :=
  er_compress_of_quad (A i) (A j) hB a _ (er_top_quadratic (A i) (A j) ha
    (er_slice_pencil A hI hK h).1) U hU

theorem er_unitary_psd_iff {m : Type} [Fintype m] [DecidableEq m]
    (U : ↥(unitary (Matrix m m ℝ))) (D : Matrix m m ℝ) :
    (((Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) U) D).PosSemidef ↔ D.PosSemidef := by
  let V : Matrix m m ℝ := U
  have hv : star V * V = 1 := U.property.1
  constructor
  · intro h
    have H := h.conjTranspose_mul_mul_same V
    change (star V * (V * D * star V) * V).PosSemidef at H
    have he : star V * (V * D * star V) * V = (star V * V) * D * (star V * V) := by
      simp only [mul_assoc]
    simpa only [he, hv, one_mul, mul_one] using H
  · intro h
    exact h.mul_mul_conjTranspose_same V

theorem er_threshold {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix m m ℝ) - A).PosSemidef ↔ ∀ i, hA.eigenvalues i ≤ t := by
  let f := (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ)) hA.eigenvectorUnitary
  have hd : f (diagonal hA.eigenvalues) = A := hA.spectral_theorem.symm
  have hc : diagonal (fun _ : m => t) = t • (1 : Matrix m m ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have he : f (diagonal (fun i => t - hA.eigenvalues i)) = t • 1 - A := by
    rw [← Matrix.diagonal_sub (fun _ : m => t) hA.eigenvalues, map_sub, hc,
      map_smul, map_one, hd]
  rw [← he, er_unitary_psd_iff, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]

theorem er_axis_trace {m : Type} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosSemidef) {a : ℝ}
    (ht : ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A).PosSemidef → a ≤ t) :
    a ≤ A.trace := by
  apply ht
  rw [er_threshold hA.isHermitian, hA.isHermitian.trace_eq_sum_eigenvalues]
  intro i
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem er_axis_data {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    {p : MvPolynomial ι ℝ} (A : ι → Matrix m m ℝ) (hI : ∑ l, A l = 1)
    (hK : hyperbolicityCone p (fun _ => 1) = {x | (∑ l, x l • A l).PosSemidef})
    {i j : ι} {k : ℕ} {a b c : ℝ} (h : er_slice p i j k a b c) (ha : 0 ≤ a) :
    (A i).PosSemidef ∧ a ≤ (A i).trace ∧
    ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A i).PosSemidef ↔ a ≤ t := by
  obtain ⟨hb, ht⟩ := er_slice_pencil A hI hK h
  have hps : (A i).PosSemidef := by
    have H := hb 0 (-1) 0 (by norm_num) (by nlinarith) (by ring)
    simpa using H
  have htop : (a • (1 : Matrix m m ℝ) - A i).PosSemidef := by
    have H := hb a 1 0 ha (by nlinarith) (by ring)
    simpa using H
  refine ⟨hps, er_axis_trace hps ht, fun t => ⟨ht t, fun hat => ?_⟩⟩
  exact (er_threshold hps.isHermitian t).mpr
    (fun l => ((er_threshold hps.isHermitian a).mp htop l).trans hat)

theorem er_attain {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {a : ℝ}
    (ht : ∀ t : ℝ, (t • (1 : Matrix m m ℝ) - A).PosSemidef ↔ a ≤ t) :
    ∃ j, hA.eigenvalues j = a ∧ ∀ l, hA.eigenvalues l ≤ a := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have H := (er_threshold hA a).mp ((ht a).mpr le_rfl)
  refine ⟨j, le_antisymm (H j) ((ht _).mp ?_), H⟩
  exact (er_threshold hA _).mpr fun l => hj l (Finset.mem_univ l)

theorem er_trace_size {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1) (a : ι → ℝ)
    (h : ∀ i, a i ≤ (A i).trace) : ∑ i, a i ≤ (Fintype.card m : ℝ) := by
  calc ∑ i, a i ≤ ∑ i, (A i).trace := Finset.sum_le_sum fun i _ => h i
       _ = (∑ i, A i).trace := (Matrix.trace_sum _ _).symm
       _ = _ := by simp [hI]

theorem er_prod_one {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι)
    (h u : ℂ) (n : ℕ) (hc : S.card = n+1) :
    (∏ l ∈ S, (h + if l=i then u else 0)) = h^n*(h + if i∈S then u else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + if l=i then u else 0)) = h^n := by
      calc _ = ∏ _l ∈ S.erase i, h := Finset.prod_congr rfl fun l hl => by
             simp [(Finset.mem_erase.mp hl).1]
           _ = _ := by simp [Finset.card_erase_of_mem hi, hc]
    simp [he, hi, mul_comm]
  · have he : (∏ l ∈ S, (h + if l=i then u else 0)) = ∏ _l ∈ S, h :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    simp [he, hi, hc, pow_succ]

theorem er_prod_two {ι : Type} [DecidableEq ι] (S : Finset ι) (i j : ι) (hij : i ≠ j)
    (h u v : ℂ) (k : ℕ) (hc : S.card = k+2) :
    (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
      h^k*(h + if i∈S then u else 0)*(h + if j∈S then v else 0) := by
  by_cases hi : i ∈ S
  · rw [← Finset.mul_prod_erase S _ hi]
    have he : (∏ l ∈ S.erase i, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S.erase i, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
    rw [he, er_prod_one _ j h v k (by simp [Finset.card_erase_of_mem hi, hc])]
    simp [hi, hij, Ne.symm hij]
    <;> ring
  · have he : (∏ l ∈ S, (h + (if l=i then u else 0) + (if l=j then v else 0))) =
        ∏ l ∈ S, (h + if l=j then v else 0) :=
      Finset.prod_congr rfl fun l hl => by
        have hn : l ≠ i := fun hli => hi (hli ▸ hl)
        simp [hn]
    rw [he, er_prod_one _ j h v (k+1) hc]
    simp [hi, pow_succ]

noncomputable def er_family {ι : Type} (D : Finset (Finset ι)) (w : Finset ι → ℝ) :
    MvPolynomial ι ℝ :=
  ∑ S ∈ D, MvPolynomial.C (w S) * ∏ l ∈ S, MvPolynomial.X l

theorem er_family_slice {ι : Type} [DecidableEq ι] (D : Finset (Finset ι)) (w : Finset ι → ℝ)
    (k : ℕ) (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1)
    (i j : ι) (hij : i ≠ j) :
    er_slice (er_family D w) i j k
      (∑ S ∈ D, if i ∈ S then w S else 0)
      (∑ S ∈ D, if j ∈ S then w S else 0)
      (∑ S ∈ D, if i ∈ S ∧ j ∈ S then w S else 0) := by
  intro t u v s
  let h := s - (t : ℂ)
  have he (l : ι) : (↑(1 : ℝ) : ℂ)*s - (er_cut i j t u v l : ℂ) =
      h + (if l=i then (u : ℂ) else 0) + (if l=j then (v : ℂ) else 0) := by
    simp only [er_cut, Complex.ofReal_sub, Complex.ofReal_one, one_mul, h]
    split_ifs <;> push_cast <;> ring
  have hx (g : ι → ℂ) (l : ι) :
      (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) g) (MvPolynomial.X l) = g l := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.X l) = _
    rw [MvPolynomial.eval₂_X]
  rw [er_eval_line]
  change (MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) _) (er_family D w) = _
  simp only [er_family, map_sum, map_mul, map_prod, MvPolynomial.eval₂Hom_C, hx, he]
  change _ = h^k*(h^2 + _*h + _)
  have hc : ∑ S ∈ D, (w S : ℂ) = 1 := by exact_mod_cast hw
  push_cast
  conv_rhs => rw [← one_mul (h^2), ← hc]
  simp only [add_mul, Finset.sum_mul, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  change (w S : ℂ) *
    (∏ l ∈ S, (h + (if l=i then (u : ℂ) else 0) + (if l=j then (v : ℂ) else 0))) = _
  rw [er_prod_two S i j hij h u v k (hk S hS)]
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [hi, hj] <;> ring

theorem er_marginal_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1) :
    (∑ i : ι, ∑ S ∈ D, if i ∈ S then w S else 0) = ((k+2 : ℕ) : ℝ) := by
  rw [Finset.sum_comm]
  calc _ = ∑ S ∈ D, ((k+2 : ℕ) : ℝ) * w S := by
         apply Finset.sum_congr rfl
         intro S hS
         have H : Finset.univ.filter (fun i : ι => i ∈ S) = S := by ext; simp
         rw [← Finset.sum_filter Finset.univ (fun i : ι => i ∈ S) (fun _ => w S),
           H, Finset.sum_const, nsmul_eq_mul, hk S hS]
       _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

theorem er_family_size {ι m : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype m] [DecidableEq m]
    (D : Finset (Finset ι)) (w : Finset ι → ℝ) (k : ℕ)
    (hk : ∀ S ∈ D, S.card = k+2) (hw : ∑ S ∈ D, w S = 1)
    (ha : ∀ i : ι, 0 ≤ ∑ S ∈ D, if i ∈ S then w S else 0)
    (A : ι → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone (er_family D w) (fun _ => 1) =
      {x | (∑ i, x i • A i).PosSemidef}) : k+2 ≤ Fintype.card m := by
  have H := er_trace_size A hI (fun i => ∑ S ∈ D, if i ∈ S then w S else 0) (by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact (er_axis_data A hI hK (er_family_slice D w k hk hw i j hj.symm) (ha i)).2.1)
  rw [er_marginal_sum D w k hk hw] at H
  exact_mod_cast H

noncomputable def er_graph : MvPolynomial (Fin 4) ℝ :=
  let X := fun i : Fin 4 => (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ)
  MvPolynomial.C (1/4 : ℝ) *
    (X 0 * X 1 * X 2 + X 0 * X 1 * X 3 + X 0 * X 2 * X 3 + X 1 * X 2 * X 3)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem er_graph_slice (i j : Fin 4) (hij : i ≠ j) :
    er_slice er_graph i j 1 (3/4) (3/4) (1/2) := by
  intro t u v s
  rw [er_eval_line]
  simp only [er_graph, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_add, er_cut]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp (config := {decide := true}) only [ite_true, ite_false]
    push_cast
    norm_num <;> ring

theorem er_graph_bounds {m : Type} [Fintype m] [DecidableEq m]
    (A : Fin 4 → Matrix m m ℝ) (hI : ∑ i, A i = 1)
    (hK : hyperbolicityCone er_graph (fun _ => 1) = {x | (∑ i, x i • A i).PosSemidef})
    (hSym : ∀ j, (A j).IsSymm) :
    3 ≤ Fintype.card m ∧
    ∀ i j : Fin 4, i ≠ j → ∀ (l : Type) (U : Matrix m l ℝ),
      (∀ v, A i *ᵥ U.col v = (3/4 : ℝ) • U.col v) →
      Uᵀ * (A j * U) = (1/12 : ℝ) • (Uᵀ * U) := by
  constructor
  · have H := er_trace_size A hI (fun _ => (3/4 : ℝ)) (by
      intro i
      obtain ⟨j, hj⟩ := exists_ne i
      exact (er_axis_data A hI hK (er_graph_slice i j hj.symm) (by norm_num)).2.1)
    norm_num at H
    exact_mod_cast H
  · intro i j hij l U hU
    have H := er_slice_compress A hI hK (er_graph_slice i j hij) (by norm_num) (hSym j) U hU
    simpa only [show (3/4 : ℝ)-(1/2)/(3/4) = 1/12 by norm_num] using H
```
