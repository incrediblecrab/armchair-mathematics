```lean
open MvPolynomial

private inductive NBound {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) : MvPolynomial ι K → Prop
  | zero : NBound w b 0
  | term (d : ι →₀ ℕ) (a : K) (h : w d ≤ b) : NBound w b (monomial d a)
  | add {f g} : NBound w b f → NBound w b g → NBound w b (f + g)

private theorem nf_support {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) (f : MvPolynomial ι K)
    (h : ∀ d ∈ f.support, w d ≤ b) : NBound w b f := by
  classical
  have build (s : Finset (ι →₀ ℕ)) (hs : ∀ d ∈ s, w d ≤ b) :
      NBound w b (∑ d ∈ s, monomial d (f.coeff d)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | @insert d s hd ih =>
      rw [Finset.sum_insert hd]
      exact .add (.term _ _ (hs _ (Finset.mem_insert_self _ _)))
        (ih fun e he => hs _ (Finset.mem_insert_of_mem he))
  exact f.as_sum.symm ▸ build f.support h

private theorem nf_coeff {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {b : ℤ} {f : MvPolynomial ι K}
    (h : NBound w b f) (d : ι →₀ ℕ) (hd : b < w d) : f.coeff d = 0 := by
  classical
  induction h with
  | zero => simp
  | term e a he =>
    have hn : e ≠ d := fun h => (not_lt_of_ge he) (h ▸ hd)
    simp [MvPolynomial.coeff_monomial, hn]
  | add _ _ ih jh => simp [ih, jh]

private theorem nf_mono {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {a b : ℤ} {f : MvPolynomial ι K}
    (h : NBound w a f) (hab : a ≤ b) : NBound w b f := by
  induction h with
  | zero => exact .zero
  | term d c hd => exact .term _ _ (hd.trans hab)
  | add _ _ ih jh => exact .add ih jh

private theorem nf_mul {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {a b : ℤ} {f g : MvPolynomial ι K}
    (hf : NBound w a f) (hg : NBound w b g) : NBound w (a+b) (f*g) := by
  induction hg with
  | zero => rw [mul_zero]; exact .zero
  | term d c hd =>
    induction hf with
    | zero => rw [zero_mul]; exact .zero
    | term e u he =>
      rw [MvPolynomial.monomial_mul_monomial]
      exact .term _ _ (by simpa only [map_add] using add_le_add he hd)
    | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | add _ _ ih jh => rw [mul_add]; exact .add ih jh

private theorem nf_power {ι K : Type*} [CommSemiring K]
    {w : (ι →₀ ℕ) →+ ℤ} {b : ℤ} {A G : MvPolynomial ι K}
    (ba : NBound w b A) (bg : NBound w (b-1) G)
    (k : ℕ) (d : ι →₀ ℕ) (hd : k • b ≤ w d) :
    ((A+G)^k).coeff d = (A^k).coeff d := by
  have bf := ba.add (nf_mono bg (by omega))
  have lift (j : ℕ) : NBound w (j • b) (A^j) ∧
      ∃ L, NBound w (j • b - 1) L ∧ (A+G)^j = A^j + L := by
    induction j with
    | zero =>
      refine ⟨?_, 0, .zero, by simp⟩
      simpa using (NBound.term (w := w) (b := 0) (0 : ι →₀ ℕ) (1 : K) (by simp))
    | succ j ih =>
      obtain ⟨bh, L, bl, eq⟩ := ih
      rw [succ_nsmul, pow_succ A]
      refine ⟨nf_mul bh ba, A^j * G + L * (A+G), ?_, ?_⟩
      · apply NBound.add
        · convert nf_mul bh bg using 1 <;> omega
        · convert nf_mul bl bf using 1 <;> omega
      · rw [pow_succ, eq]
        ring
  obtain ⟨_, L, bl, eq⟩ := lift k
  rw [eq, MvPolynomial.coeff_add, nf_coeff bl d (by omega), add_zero]

theorem newton_face_power_coeff {ι K : Type*} [CommSemiring K]
    (w : (ι →₀ ℕ) →+ ℤ) (b : ℤ) (A G : MvPolynomial ι K)
    (ha : ∀ d ∈ A.support, w d ≤ b) (hg : ∀ d ∈ G.support, w d < b)
    (k : ℕ) (d : ι →₀ ℕ) (hd : k • b ≤ w d) :
    ((A+G)^k).coeff d = (A^k).coeff d :=
  nf_power (nf_support w b A ha)
    (nf_support w (b-1) G (fun e he => by have := hg e he; omega)) k d hd

private theorem nf_scale {ι K : Type*} [CommSemiring K]
    (e : ι →₀ ℕ) (s : K) (m : ℕ) :
    monomial e s * (m : MvPolynomial ι K) = monomial e (s * (m : K)) := by
  have hm : (m : MvPolynomial ι K) = monomial 0 (m : K) :=
    (map_natCast (C (σ := ι) (R := K)) m).symm
  rw [hm, MvPolynomial.monomial_mul_monomial, add_zero]

private theorem nf_binom {ι K : Type*} [CommSemiring K]
    (a b : ι →₀ ℕ) (k : ℕ) :
    (monomial a (1 : K) + monomial b 1)^k =
      ∑ i ∈ Finset.range (k+1), monomial (i • a + (k-i) • b) (k.choose i : K) := by
  rw [add_pow]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, nf_scale,
    one_pow, one_mul]

private theorem nf_trinom {ι K : Type*} [CommSemiring K]
    (a b c : ι →₀ ℕ) (k : ℕ) :
    (monomial a (1 : K) + monomial b 1 + monomial c 1)^k =
      ∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (j+1),
        monomial (i • a + (j-i) • b + (k-j) • c)
          ((j.choose i : K) * (k.choose j : K)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [nf_binom, Finset.sum_mul, Finset.sum_mul]
  simp only [MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, nf_scale,
    one_pow, mul_one]

private theorem nf_choose {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {n k : ℕ} (hn : n < p) (hk : k ≤ n) : (n.choose k : K) ≠ 0 := by
  have fac (a : ℕ) (ha : a < p) : (a.factorial : K) ≠ 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hcast : ((a+1 : ℕ) : K) ≠ 0 := by
        intro hz
        exact (not_le_of_gt ha) (Nat.le_of_dvd (Nat.succ_pos a)
          ((CharP.cast_eq_zero_iff K p _).mp hz))
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero hcast (ih (by omega))
  have h := congrArg (fun a : ℕ => (a : K)) (Nat.choose_mul_factorial_mul_factorial hk)
  simp only [Nat.cast_mul] at h
  intro hz
  rw [hz, zero_mul, zero_mul] at h
  exact fac n hn h.symm

noncomputable def faceExp (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a,b,c]

@[simp] private theorem fe0 (a b c : ℕ) : faceExp a b c 0 = a := rfl
@[simp] private theorem fe1 (a b c : ℕ) : faceExp a b c 1 = b := rfl
@[simp] private theorem fe2 (a b c : ℕ) : faceExp a b c 2 = c := rfl

private def faceWt : (Fin 3 →₀ ℕ) →+ ℤ where
  toFun := fun d => ((d 0 + d 1 + d 2 : ℕ) : ℤ)
  map_zero' := by simp
  map_add' := by intro a b; simp [Finsupp.add_apply] <;> ring

@[simp] private theorem fw_exp (a b c : ℕ) :
    faceWt (faceExp a b c) = (a : ℤ) + b + c := by
  change ((faceExp a b c 0 + faceExp a b c 1 + faceExp a b c 2 : ℕ) : ℤ) = _
  simp

private theorem nf_tail {K : Type*} [CommSemiring K] (G : MvPolynomial (Fin 3) K)
    (b : ℕ) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < b) :
    NBound faceWt ((b : ℤ)-1) G := by
  apply nf_support
  intro e he
  have h := hg e he
  change ((e 0 + e 1 + e 2 : ℕ) : ℤ) ≤ (b : ℤ)-1
  omega

noncomputable def quarticFace {K : Type*} [CommSemiring K] : MvPolynomial (Fin 3) K :=
  monomial (faceExp 2 2 0) 1 + monomial (faceExp 0 0 4) 1

noncomputable def sexticFace {K : Type*} [CommSemiring K] : MvPolynomial (Fin 3) K :=
  monomial (faceExp 4 2 0) 1 + monomial (faceExp 0 4 2) 1 + monomial (faceExp 2 0 4) 1

theorem quartic_face_coefficient {K : Type*} [CommSemiring K] (r : ℕ)
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 4) :
    ((quarticFace + G)^(2*r)).coeff ((2*r) • faceExp 1 1 2) = ((2*r).choose r : K) := by
  classical
  let a := faceExp 2 2 0
  let b := faceExp 0 0 4
  let m := faceExp 1 1 2
  have ba : NBound faceWt 4 (quarticFace (K := K)) :=
    .add (.term _ _ (by norm_num)) (.term _ _ (by norm_num))
  rw [nf_power ba (nf_tail G 4 hg) _ _ (by rw [map_nsmul]; norm_num)]
  change ((monomial a (1 : K) + monomial b 1)^(2*r)).coeff ((2*r) • m) = _
  rw [nf_binom, MvPolynomial.coeff_sum, Finset.sum_eq_single r]
  · have eq : r • a + (2*r-r) • b = (2*r) • m := by
      ext j
      fin_cases j <;> simp [a,b,m,Finsupp.smul_apply,nsmul_eq_mul] <;> omega
    simp [MvPolynomial.coeff_monomial, eq]
  · intro j _ hj
    have ne : j • a + (2*r-j) • b ≠ (2*r) • m := by
      intro eq
      have ex := congrArg (fun v : Fin 3 →₀ ℕ => v 0) eq
      simp [a,b,m,Finsupp.smul_apply,nsmul_eq_mul] at ex
      omega
    simp [MvPolynomial.coeff_monomial, ne]
  · intro hr
    exact (hr (Finset.mem_range.mpr (by omega))).elim

theorem sextic_face_coefficient {K : Type*} [CommSemiring K] (r : ℕ)
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 6) :
    ((sexticFace + G)^(3*r)).coeff ((3*r) • faceExp 2 2 2) =
      ((2*r).choose r : K) * ((3*r).choose (2*r) : K) := by
  classical
  let a := faceExp 4 2 0
  let b := faceExp 0 4 2
  let c := faceExp 2 0 4
  let m := faceExp 2 2 2
  have ba : NBound faceWt 6 (sexticFace (K := K)) :=
    .add (.add (.term _ _ (by norm_num)) (.term _ _ (by norm_num))) (.term _ _ (by norm_num))
  rw [nf_power ba (nf_tail G 6 hg) _ _ (by rw [map_nsmul]; norm_num)]
  change ((monomial a (1 : K) + monomial b 1 + monomial c 1)^(3*r)).coeff ((3*r) • m) = _
  rw [nf_trinom, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum]
  have unique' (j i : ℕ) (hj : j ≤ 3*r) (hi : i ≤ j)
      (eq : i • a + (j-i) • b + (3*r-j) • c = (3*r) • m) : i = r ∧ j = 2*r := by
    have ex := congrArg (fun v : Fin 3 →₀ ℕ => v 0) eq
    have ey := congrArg (fun v : Fin 3 →₀ ℕ => v 1) eq
    simp [a,b,c,m,Finsupp.smul_apply,nsmul_eq_mul] at ex ey
    omega
  rw [Finset.sum_eq_single (2*r)]
  · rw [Finset.sum_eq_single r]
    · have eq : r • a + (2*r-r) • b + (3*r-2*r) • c = (3*r) • m := by
        ext t
        fin_cases t <;> simp [a,b,c,m,Finsupp.smul_apply,nsmul_eq_mul] <;> omega
      simp [MvPolynomial.coeff_monomial, eq]
    · intro i hi hin
      have ne : i • a + (2*r-i) • b + (3*r-2*r) • c ≠ (3*r) • m := fun e =>
        hin (unique' _ _ (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) e).1
      simp [MvPolynomial.coeff_monomial, ne]
    · intro hr
      exact (hr (Finset.mem_range.mpr (by omega))).elim
  · intro j hj hjm
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i • a + (j-i) • b + (3*r-j) • c ≠ (3*r) • m := fun e =>
      hjm (unique' _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) e).2
    simp [MvPolynomial.coeff_monomial, ne]
  · intro hr
    exact (hr (Finset.mem_range.mpr (by omega))).elim

theorem quartic_face_not_divergence {K : Type*} [Field K] (r : ℕ) [CharP K (2*r+1)]
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 4) :
    ¬ ∃ B : Fin 3 → MvPolynomial (Fin 3) K,
      monomial (faceExp 0 0 1) 1 * (quarticFace + G)^(2*r) = ∑ i, pderiv i (B i) := by
  apply Problem.exposed_coeff_not_divergence (2*r) _ (faceExp 1 1 2)
  · intro i
    fin_cases i <;> rfl
  · rw [quartic_face_coefficient r G hg]
    exact nf_choose (2*r+1) (by omega) (by omega)

theorem sextic_face_not_divergence {K : Type*} [Field K] (r : ℕ) [CharP K (3*r+1)]
    (G : MvPolynomial (Fin 3) K) (hg : ∀ e ∈ G.support, e 0 + e 1 + e 2 < 6) :
    ¬ ∃ B : Fin 3 → MvPolynomial (Fin 3) K,
      monomial (faceExp 1 1 1) 1 * (sexticFace + G)^(3*r) = ∑ i, pderiv i (B i) := by
  apply Problem.exposed_coeff_not_divergence (3*r) _ (faceExp 2 2 2)
  · intro i
    fin_cases i <;> rfl
  · rw [sextic_face_coefficient r G hg]
    exact mul_ne_zero (nf_choose (3*r+1) (by omega) (by omega))
      (nf_choose (3*r+1) (by omega) (by omega))
```
