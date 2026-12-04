import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


-- from e01/library/l00
open Polynomial in
theorem kr_line_degree_bound (d M : ℕ) (p q r s : Polynomial ℂ)
    (hp : 4 ≤ p.natDegree) (hq : 1 ≤ q.natDegree)
    (hpM : p.natDegree ≤ M) (hrM : r.natDegree ≤ M) (hsM : s.natDegree ≤ M)
    (h : p + p ^ d * q + r ^ 2 + s ^ 3 = 0) :
    4 * d + 1 ≤ 3 * M := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have he : p ^ d * q = -(p + r ^ 2 + s ^ 3) := by linear_combination h
  have hn := congrArg Polynomial.natDegree he
  rw [natDegree_mul (pow_ne_zero d hp0) hq0, natDegree_pow, natDegree_neg] at hn
  have h₁ := natDegree_add_le p (r ^ 2)
  have h₂ := natDegree_add_le (p + r ^ 2) (s ^ 3)
  simp only [natDegree_pow] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left d hp
  simp only [Nat.mul_comm d] at h₃ hn
  omega

-- from e02/library/l00
open MvPolynomial

private theorem qc_chain {ι : Type} [Fintype ι] {R : Type} [CommRing R] [Algebra ℂ R]
    (F : MvPolynomial ι ℂ →ₐ[ℂ] R) (D : MvPolynomial ι ℂ → R)
    (hC : ∀ c, D (C c) = 0)
    (hadd : ∀ p q, D (p + q) = D p + D q)
    (hmul : ∀ p q, D (p * q) = D p * F q + F p * D q)
    (p : MvPolynomial ι ℂ) :
    D p = ∑ i, D (X i) * F (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq => simp [hadd, mul_add, Finset.sum_add_distrib, ← hp, ← hq]
  | mul_X p j hp =>
    rw [hmul, hp, Finset.sum_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
      Finset.sum_add_distrib, pderiv_X]
    simp [Pi.single_apply, mul_comm, mul_left_comm, apply_ite F, add_comm]

private theorem qc_slice {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ) :
    ∃ a : Fin (n+1) → MvPolynomial (Fin (n+1)) ℂ,
      (∑ i, a i * pderiv i (e Polynomial.X)) = 1 := by
  let D := fun p => e (Polynomial.derivative (e.symm p))
  refine ⟨fun i => D (X i), ?_⟩
  have hc : ∀ c : ℂ, D (C c) = 0 := by
    intro c
    change e (Polynomial.derivative (e.symm (algebraMap ℂ _ c))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have h := qc_chain (AlgHom.id ℂ _) D hc
    (by intro p q; simp [D])
    (by intro p q; simp [D, Polynomial.derivative_mul, add_comm, mul_comm])
    (e Polynomial.X)
  simpa [D] using h.symm

private theorem qc_pddeg {ι : Type} (p : MvPolynomial ι ℂ) (i : ι)
    {k : ℕ} (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  conv_lhs => arg 1; arg 2; rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro d hd
  rw [pderiv_monomial]
  by_cases hi : d i = 0
  · simp [hi]
  have hc : p.coeff d * (d i : ℂ) ≠ 0 :=
    mul_ne_zero (mem_support_iff.mp hd) (by exact_mod_cast hi)
  rw [totalDegree_monomial _ hc]
  have he : (d - Finsupp.single i 1) + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hs := congrArg (fun t : ι →₀ ℕ => t.sum fun _ m => m) he
  simp only [Finsupp.sum_add_index' (h := fun (_ : ι) (m : ℕ) => m)
    (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
    (h := fun (_ : ι) (m : ℕ) => m) (by rfl)] at hs
  have := (le_totalDegree hd).trans hp
  omega

private theorem qc_small {ι : Type} [Fintype ι] (d : ι →₀ ℕ)
    (h : (d.sum fun _ k => k) ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  classical
  by_cases hd : d = 0
  · exact Or.inl hd
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! hh
    exact hd (Finsupp.ext hh)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have he := Finset.sum_erase_add (s := Finset.univ) (fun j => d j) (Finset.mem_univ i)
  have hi1 : d i = 1 := by omega
  have hz : ∑ j ∈ Finset.univ.erase i, d j = 0 := by omega
  refine Or.inr ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst j; simpa using hi1
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  have hle := Finset.single_le_sum (f := fun t => d t) (fun t _ => Nat.zero_le _) hmem
  simp [Finsupp.single_eq_of_ne hj, Nat.eq_zero_of_le_zero (hle.trans hz.le)]

private theorem qc_affine {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ)
    (hp : p.totalDegree ≤ 1) :
    ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ x, eval x p = eval 0 p + L x := by
  classical
  have ht (d : ι →₀ ℕ) (hd : d ∈ p.support) :
      ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ x,
        eval x (monomial d (p.coeff d)) = eval 0 (monomial d (p.coeff d)) + L x := by
    rcases qc_small d ((le_totalDegree hd).trans hp) with rfl | ⟨i, rfl⟩
    · exact ⟨0, by simp [monomial_zero']⟩
    · refine ⟨p.coeff (Finsupp.single i 1) • LinearMap.proj i, ?_⟩
      intro x
      simp [monomial_eq, Finsupp.prod_single_index, smul_eq_mul]
  choose! L hL using ht
  refine ⟨∑ d ∈ p.support, L d, fun x => ?_⟩
  have H (y : ι → ℂ) :
      eval y p = ∑ d ∈ p.support, eval y (monomial d (p.coeff d)) := by
    conv_lhs => arg 2; rw [p.as_sum]
    rw [map_sum]
  rw [H x, H 0, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d hd => hL d hd x

private theorem qc_direction {ι : Type} [Fintype ι] (p : MvPolynomial ι ℂ)
    (a : ι → MvPolynomial ι ℂ) (ha : (∑ i, a i * pderiv i p) = 1)
    (hlin : ∀ i, ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ x,
      eval x (pderiv i p) = eval 0 (pderiv i p) + L x) :
    ∃ v : ι → ℂ, (∑ i, C (v i) * pderiv i p) = 1 := by
  classical
  choose L hL using hlin
  let M := LinearMap.pi L
  let b := fun i => eval 0 (pderiv i p)
  have hg (x : ι → ℂ) : (fun i => eval x (pderiv i p)) = b + M x := by
    funext i
    exact hL i x
  have hb : b ∉ M.range := by
    rintro ⟨x, hx⟩
    have hz : (fun i => eval (-x) (pderiv i p)) = 0 := by
      rw [hg, map_neg, hx, add_neg_cancel]
    have hz' (i : ι) : eval (-x) (pderiv i p) = 0 := congrFun hz i
    have he := congrArg (eval (-x)) ha
    simp [map_sum, hz'] at he
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hb
  let g := (f b)⁻¹ • f
  have hg1 : g b = 1 := by simp [g, smul_eq_mul, hf]
  have hg0 (x : ι → ℂ) : g (M x) = 0 := by
    have h : f (M x) = 0 := hk (LinearMap.mem_range_self M x)
    simp [g, h]
  refine ⟨fun i => g (Pi.single i 1), MvPolynomial.funext fun x => ?_⟩
  have decomp (y : ι → ℂ) :
      (∑ i, g (Pi.single i 1) * y i) = g y := by
    calc
      _ = ∑ i, g (Pi.single i (y i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have hh : (Pi.single i (y i) : ι → ℂ) = y i • Pi.single i 1 := by
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [h]
        rw [hh, map_smul, smul_eq_mul, mul_comm]
      _ = g y := by rw [← map_sum, Finset.univ_sum_single]
  simp only [map_sum, map_mul, eval_C, map_one]
  rw [decomp (fun i => eval x (pderiv i p)), hg, map_add, hg0, add_zero, hg1]

private theorem qc_chart {n : ℕ} (v : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : v i ≠ 0) :
    ∃ E : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ),
      ∀ k, Polynomial.derivative (E (X k)) = E (C (v k)) := by
  classical
  let R := MvPolynomial (Fin n) ℂ
  let S := MvPolynomial (Fin (n+1)) ℂ
  let z : Fin (n+1) → R := i.insertNth 0 (fun j => X j)
  let F : S →ₐ[ℂ] Polynomial R := aeval fun k =>
    Polynomial.C (z k) + Polynomial.C (C (v k)) * Polynomial.X
  let t : S := C (v i)⁻¹ * X i
  let Y : R →ₐ[ℂ] S := aeval fun j => X (i.succAbove j) - C (v (i.succAbove j)) * t
  let G : Polynomial R →ₐ[ℂ] S := Polynomial.eval₂AlgHom Y t (fun _ => Commute.all _ _)
  have FX (k : Fin (n+1)) : F (X k) =
      Polynomial.C (z k) + Polynomial.C (C (v k)) * Polynomial.X := aeval_X _ _
  have FC (c : ℂ) : F (C c) = Polynomial.C (C c) := F.commutes c
  have GC (r : R) : G (Polynomial.C r) = Y r := by
    simp [G, Polynomial.eval₂AlgHom_apply]
  have GX : G Polynomial.X = t := by simp [G, Polynomial.eval₂AlgHom_apply]
  have YC (c : ℂ) : Y (C c) = C c := Y.commutes c
  have YX (j : Fin n) : Y (X j) = X (i.succAbove j) - C (v (i.succAbove j)) * t :=
    aeval_X _ _
  have zi : z i = 0 := Fin.insertNth_apply_same _ _ _
  have zj (j : Fin n) : z (i.succAbove j) = X j := Fin.insertNth_apply_succAbove _ _ _ _
  have Ft : F t = Polynomial.X := by
    dsimp only [t]
    rw [map_mul, FC, FX, zi, map_zero, zero_add, ← mul_assoc, ← map_mul, ← map_mul,
      inv_mul_cancel₀ hi, map_one, map_one, one_mul]
  have vt : C (v i) * t = X i := by
    simp only [t, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hi, map_one, one_mul]
  have FY (j : Fin n) : F (Y (X j)) = Polynomial.C (X j) := by
    rw [YX, map_sub, map_mul, FC, Ft, FX, zj, add_sub_cancel_right]
  have hFG : F.comp G = AlgHom.id ℂ (Polynomial R) := by
    apply Polynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro j
      change F (G (Polynomial.C (X j))) = Polynomial.C (X j)
      rw [GC, FY]
    · change F (G Polynomial.X) = Polynomial.X
      rw [GX, Ft]
  have hGF : G.comp F = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro k
    change G (F (X k)) = X k
    rw [FX, map_add, map_mul, GC, GC, GX, YC]
    refine i.succAboveCases ?_ (fun j => ?_) k
    · rw [zi, map_zero, zero_add, vt]
    · rw [zj, YX, sub_add_cancel]
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF, fun k => ?_⟩
  change Polynomial.derivative (F (X k)) = F (C (v k))
  simp [FX, FC, Polynomial.derivative_mul]

private theorem qc_rectify {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℂ)
    (v : Fin (n+1) → ℂ) (hv : (∑ i, C (v i) * pderiv i p) = 1) :
    ∃ E : MvPolynomial (Fin (n+1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin n) ℂ),
      E p = Polynomial.X := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    simp [h] at hv
  obtain ⟨E, hE⟩ := qc_chart v i hi
  have HC (c : ℂ) : E (C c) = Polynomial.C (C c) := E.commutes c
  have hd : Polynomial.derivative (E p) = 1 := by
    calc
      _ = ∑ j, Polynomial.derivative (E (X j)) * E (pderiv j p) :=
        qc_chain E.toAlgHom (fun q => Polynomial.derivative (E q))
          (by intro c; simp [HC])
          (by intro q r; simp)
          (by intro q r; simp [Polynomial.derivative_mul, mul_comm, add_comm]) p
      _ = E (∑ j, C (v j) * pderiv j p) := by simp only [map_sum, map_mul, hE]
      _ = 1 := by rw [hv, map_one]
  let q := E p - Polynomial.X
  let c := q.coeff 0
  have hq : Polynomial.derivative q = 0 := by simp [q, Polynomial.derivative_sub, hd]
  have hs := Polynomial.eq_C_of_derivative_eq_zero hq
  change E p - Polynomial.X = Polynomial.C c at hs
  have hshape : E p = Polynomial.X + Polynomial.C c := by linear_combination hs
  refine ⟨E.trans ((Polynomial.algEquivAevalXAddC (-c)).restrictScalars ℂ), ?_⟩
  change Polynomial.algEquivAevalXAddC (-c) (E p) = Polynomial.X
  rw [hshape, Polynomial.algEquivAevalXAddC_apply, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
  change Polynomial.X + Polynomial.C (-c) + Polynomial.C c = Polynomial.X
  rw [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]

private def qc_cc (R : Type) [CommRing R] [Algebra ℂ R] : Polynomial R →ₐ[ℂ] R :=
  { Polynomial.constantCoeff with
    commutes' := fun c => by simp [Polynomial.algebraMap_apply] }

private theorem qc_drop {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (H : Polynomial A →ₐ[ℂ] B) (h : H Polynomial.X = 0) (p : Polynomial A) :
    H (Polynomial.C (qc_cc A p)) = H p := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  have he := congrArg H hq
  rw [map_sub, map_mul, h, zero_mul, sub_eq_zero] at he
  exact he.symm

private theorem qc_descend {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B) (h : e Polynomial.X = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  let H := (qc_cc B).comp e.toAlgHom
  let K := (qc_cc A).comp e.symm.toAlgHom
  have h' : e.symm Polynomial.X = Polynomial.X := by rw [← h, e.symm_apply_apply]
  have hH : H Polynomial.X = 0 := by
    change qc_cc B (e Polynomial.X) = 0
    rw [h]; exact Polynomial.coeff_X_zero
  have hK : K Polynomial.X = 0 := by
    change qc_cc A (e.symm Polynomial.X) = 0
    rw [h']; exact Polynomial.coeff_X_zero
  refine ⟨AlgEquiv.ofAlgHom (H.comp Polynomial.CAlgHom) (K.comp Polynomial.CAlgHom) ?_ ?_⟩
  · ext b
    change H (Polynomial.C (qc_cc A (e.symm (Polynomial.C b)))) = b
    rw [qc_drop H hH]
    change qc_cc B (e (e.symm (Polynomial.C b))) = b
    rw [e.apply_symm_apply]; exact Polynomial.coeff_C_zero
  · ext a
    change K (Polynomial.C (qc_cc B (e (Polynomial.C a)))) = a
    rw [qc_drop K hK]
    change qc_cc A (e.symm <| e (Polynomial.C a)) = a
    rw [e.symm_apply_apply]; exact Polynomial.coeff_C_zero

theorem cancellation_of_quadratic_slice (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (hdeg : (e Polynomial.X).totalDegree ≤ 2) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  obtain ⟨a, ha⟩ := qc_slice e
  obtain ⟨v, hv⟩ := qc_direction (e Polynomial.X) a ha
    (fun i => qc_affine _ (qc_pddeg _ i (k := 1) hdeg))
  obtain ⟨E, hE⟩ := qc_rectify (e Polynomial.X) v hv
  exact qc_descend (e.trans E) hE

-- from e04/library/l00
open MvPolynomial

private noncomputable def rfForm {ι : Type} [Fintype ι] (u : ι → ℂ) :
    (ι → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, u i • LinearMap.proj i

private theorem rfForm_apply {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    rfForm u v = ∑ i, u i * v i := by
  simp [rfForm, LinearMap.sum_apply, smul_eq_mul]

private theorem rfForm_comm {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    rfForm u v = rfForm v u := by
  simp only [rfForm_apply, mul_comm]

private theorem rf_rep {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℂ) →ₗ[ℂ] ℂ) (v : ι → ℂ) :
    rfForm (fun i => g (Pi.single i 1)) v = g v := by
  rw [rfForm_apply]
  calc
    _ = ∑ i, g (Pi.single i (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : (Pi.single i (v i) : ι → ℂ) = v i • Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj]
      rw [h, map_smul, smul_eq_mul, mul_comm]
    _ = g v := by rw [← map_sum, Finset.univ_sum_single]

private theorem rf_sep {ι : Type} (W : Submodule ℂ (ι → ℂ)) (l : ι → ℂ)
    (hl : l ∉ W) :
    ∃ g : (ι → ℂ) →ₗ[ℂ] ℂ, g l = 1 ∧ ∀ w ∈ W, g w = 0 := by
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hl
  refine ⟨(f l)⁻¹ • f, by simp [smul_eq_mul, hf], ?_⟩
  intro w hw
  have h : f w = 0 := hk hw
  simp [h]

private theorem rf_kernel {ι : Type} [Fintype ι]
    (H : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hs : ∀ x y, rfForm (H x) y = rfForm (H y) x)
    (l : ι → ℂ) (hl : l ∉ H.range) :
    ∃ z, H z = 0 ∧ rfForm l z = 1 := by
  classical
  obtain ⟨g, hg, hg0⟩ := rf_sep H.range l hl
  let z : ι → ℂ := fun i => g (Pi.single i 1)
  have hz (x : ι → ℂ) : rfForm x z = g x :=
    (rfForm_comm x z).trans (rf_rep g x)
  refine ⟨z, ?_, (hz l).trans hg⟩
  ext j
  have h := (hs z (Pi.single j 1)).trans
    ((hz _).trans (hg0 _ (LinearMap.mem_range_self H _)))
  simpa [rfForm_apply, Pi.single_apply, mul_ite] using h

private theorem rf_scalar_root (g : Polynomial ℂ) (hg : 2 ≤ g.natDegree) (m c : ℂ) :
    ∃ t : ℂ, g.eval t + m * t = c := by
  let a : Polynomial ℂ := Polynomial.C m * Polynomial.X - Polynomial.C c
  have ha : a.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  have hd : (g + a).natDegree = g.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (g + a) (by
    intro he
    have hz : (g + a).natDegree = 0 := by simp [Polynomial.natDegree, he]
    omega)
  change (g + (Polynomial.C m * Polynomial.X - Polynomial.C c)).eval t = 0 at ht
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at ht
  exact ⟨t, by linear_combination ht⟩

private theorem rf_feedback_root (g : Polynomial ℂ) (hg : 2 ≤ g.natDegree) (k d : ℂ) :
    ∃ t : ℂ, t + k * g.eval t = d := by
  by_cases hk : k = 0
  · exact ⟨d, by simp [hk]⟩
  obtain ⟨t, ht⟩ := rf_scalar_root g hg k⁻¹ (k⁻¹ * d)
  have he := congrArg (fun z : ℂ => k * z) ht
  exact ⟨t, by simpa [mul_add, ← mul_assoc, hk, add_comm] using he⟩

private theorem rf_critical {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V) (L : V →ₗ[ℂ] ℂ) (l b : V)
    (hker : l ∉ H.range → ∃ z, H z = 0 ∧ L z = 1)
    (g : Polynomial ℂ) (hg : 2 ≤ g.natDegree)
    (hb : b ∈ H.range ⊔ ℂ ∙ l) :
    ∃ x : V, b + H x + g.eval (L x) • l = 0 := by
  obtain ⟨_, ⟨u, rfl⟩, w, hw, hu⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases hl : l ∈ H.range
  · obtain ⟨y, hy⟩ := hl
    let x₀ := -u - c • y
    have h₀ : H x₀ = -b := by
      rw [← hu]
      simp only [x₀, map_sub, map_neg, map_smul, hy]
      abel
    obtain ⟨t, ht⟩ := rf_feedback_root g hg (L y) (L x₀)
    have hx : L (x₀ - g.eval t • y) = t := by
      simp only [map_sub, map_smul, smul_eq_mul]
      linear_combination -ht
    refine ⟨x₀ - g.eval t • y, ?_⟩
    rw [hx, map_sub, map_smul, h₀, hy]
    abel
  · obtain ⟨z, hz, hL⟩ := hker hl
    obtain ⟨t, ht⟩ := rf_scalar_root g hg 0 (-c)
    have he : g.eval t = -c := by simpa using ht
    let x := -u + (t + L u) • z
    have hx : L x = t := by
      simp only [x, map_add, map_neg, map_smul, smul_eq_mul, hL, mul_one]
      ring
    have hHx : H x = -H u := by simp [x, hz]
    refine ⟨x, ?_⟩
    rw [hx, he, hHx, ← hu, neg_smul]
    abel

private noncomputable def rfLin {ι : Type} [Fintype ι] (u : ι → ℂ) :
    MvPolynomial ι ℂ :=
  ∑ i, C (u i) * X i

private theorem rfLin_eval {ι : Type} [Fintype ι] (u x : ι → ℂ) :
    eval x (rfLin u) = rfForm u x := by
  simp [rfLin, rfForm_apply, map_sum]

private theorem rfLin_pd {ι : Type} [Fintype ι] (u : ι → ℂ) (j : ι) :
    pderiv j (rfLin u) = C (u j) := by
  classical
  simp [rfLin, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X,
    Pi.single_apply, mul_ite]

private theorem rf_quadratic_gradient {ι : Type} [Fintype ι] (q : MvPolynomial ι ℂ)
    (hq : q.totalDegree ≤ 2) :
    ∃ (b : ι → ℂ) (H : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)),
      (∀ x i, eval x (pderiv i q) = b i + H x i) ∧
      (∀ x y, rfForm (H x) y = rfForm (H y) x) := by
  classical
  choose L hL using fun i : ι =>
    qc_affine (pderiv i q) (qc_pddeg q i (k := 1) hq)
  let l := fun i j : ι => L i (Pi.single j 1)
  have hpoly (i : ι) :
      pderiv i q = C (eval 0 (pderiv i q)) + rfLin (l i) := by
    apply MvPolynomial.funext
    intro x
    rw [map_add, eval_C, rfLin_eval]
    exact (hL i x).trans (congrArg (_ + ·) (rf_rep (L i) x).symm)
  have hc (i j : ι) : eval (0 : ι → ℂ) (pderiv j (pderiv i q)) = l i j := by
    rw [hpoly i, map_add, pderiv_C, zero_add, rfLin_pd, eval_C]
  have hs (i j : ι) : l i j = l j i :=
    (hc i j).symm.trans ((congrArg (eval (0 : ι → ℂ)) (pderiv_comm j i q)).trans (hc j i))
  refine ⟨fun i => eval 0 (pderiv i q), LinearMap.pi L, fun x i => hL i x, ?_⟩
  intro x y
  simp only [rfForm_apply]
  change (∑ i, L i x * y i) = ∑ i, L i y * x i
  have hr (i : ι) (v : ι → ℂ) : L i v = ∑ j, l i j * v j := by
    simpa only [rfForm_apply] using (rf_rep (L i) v).symm
  simp only [hr, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hs i j]
    ring

private theorem rf_aeval_pd {ι : Type} (i : ι) (u : MvPolynomial ι ℂ)
    (f : Polynomial ℂ) :
    pderiv i (Polynomial.aeval u f) =
      Polynomial.aeval u (Polynomial.derivative f) * pderiv i u := by
  have hC (c : ℂ) : Polynomial.aeval u (Polynomial.C c) = C c :=
    Polynomial.aeval_C u c
  have step (p : Polynomial ℂ)
      (hp : pderiv i (Polynomial.aeval u p) =
        Polynomial.aeval u (Polynomial.derivative p) * pderiv i u) :
      pderiv i (Polynomial.aeval u (p * Polynomial.X)) =
        Polynomial.aeval u (Polynomial.derivative (p * Polynomial.X)) * pderiv i u := by
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, Polynomial.aeval_X,
      Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add]
    ring
  induction f using Polynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private theorem rf_eval_aeval {ι : Type} (x : ι → ℂ) (u : MvPolynomial ι ℂ)
    (f : Polynomial ℂ) :
    eval x (Polynomial.aeval u f) = f.eval (eval x u) := by
  exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) u f).symm

private theorem rf_aeval_degree {ι : Type} (u : MvPolynomial ι ℂ)
    (hu : u.totalDegree ≤ 1) (f : Polynomial ℂ) :
    (Polynomial.aeval u f).totalDegree ≤ f.natDegree := by
  classical
  have hC (c : ℂ) : Polynomial.aeval u (Polynomial.C c) = C c :=
    Polynomial.aeval_C u c
  have he := congrArg (Polynomial.aeval u) f.as_sum_support_C_mul_X_pow
  simp only [map_sum, map_mul, map_pow, hC, Polynomial.aeval_X] at he
  rw [he]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i hi
  calc
    _ ≤ (C (f.coeff i) : MvPolynomial ι ℂ).totalDegree + (u ^ i).totalDegree :=
      totalDegree_mul _ _
    _ ≤ i * u.totalDegree := by
      simpa only [totalDegree_C, zero_add] using totalDegree_pow u i
    _ ≤ i * 1 := Nat.mul_le_mul_left i hu
    _ ≤ f.natDegree := by
      rw [Nat.mul_one]
      exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)

private theorem rf_lin_degree {ι : Type} [Fintype ι] (l : ι → ℂ) :
    (rfLin l).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem rf_direction {ι : Type} [Fintype ι]
    (s : MvPolynomial ι ℂ) (a : ι → MvPolynomial ι ℂ)
    (ha : (∑ i, a i * pderiv i s) = 1)
    (H : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    (hs : ∀ x y, rfForm (H x) y = rfForm (H y) x)
    (l b : ι → ℂ) (g : Polynomial ℂ) (hg : 2 ≤ g.natDegree)
    (hgrad : ∀ x, (fun i => eval x (pderiv i s)) =
      b + H x + g.eval (rfForm l x) • l) :
    ∃ v : ι → ℂ, (∑ i, C (v i) * pderiv i s) = 1 := by
  classical
  let W : Submodule ℂ (ι → ℂ) := H.range ⊔ ℂ ∙ l
  have hb : b ∉ W := by
    intro hw
    obtain ⟨x, hx⟩ := rf_critical H (rfForm l) l b (rf_kernel H hs l) g hg hw
    have hz := (hgrad x).trans hx
    have hz' (i : ι) : eval x (pderiv i s) = 0 := congrFun hz i
    have he := congrArg (eval x) ha
    simp [map_sum, hz'] at he
  obtain ⟨G, hGb, hG⟩ := rf_sep W b hb
  have hH (x : ι → ℂ) : G (H x) = 0 :=
    hG _ ((show H.range ≤ W from le_sup_left) (LinearMap.mem_range_self H x))
  have hl : G l = 0 :=
    hG _ ((show ℂ ∙ l ≤ W from le_sup_right)
      (Submodule.mem_span_singleton.mpr ⟨1, one_smul ℂ l⟩))
  refine ⟨fun i => G (Pi.single i 1), MvPolynomial.funext fun x => ?_⟩
  simp only [map_sum, map_mul, eval_C, map_one]
  calc
    _ = G (fun i => eval x (pderiv i s)) := by
      simpa only [rfForm_apply] using rf_rep G (fun i => eval x (pderiv i s))
    _ = 1 := by rw [hgrad]; simp [hGb, hH, hl]

theorem cancellation_of_quadratic_plus_univariate_slice
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (q : MvPolynomial (Fin (n + 1)) ℂ) (l : Fin (n + 1) → ℂ) (f : Polynomial ℂ)
    (hq : q.totalDegree ≤ 2)
    (hshape : e Polynomial.X = q + Polynomial.aeval (∑ i, C (l i) * X i) f) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  change e Polynomial.X = q + Polynomial.aeval (rfLin l) f at hshape
  by_cases hf : f.natDegree ≤ 2
  · apply cancellation_of_quadratic_slice n A e
    rw [hshape]
    exact (totalDegree_add _ _).trans
      (max_le hq ((rf_aeval_degree _ (rf_lin_degree l) f).trans hf))
  have hg : 2 ≤ f.derivative.natDegree := by
    rw [Polynomial.natDegree_derivative]
    omega
  obtain ⟨b, H, hqg, hs⟩ := rf_quadratic_gradient q hq
  have hgrad (x : Fin (n + 1) → ℂ) :
      (fun i => eval x (pderiv i (e Polynomial.X))) =
        b + H x + f.derivative.eval (rfForm l x) • l := by
    funext i
    change eval x (pderiv i (e Polynomial.X)) =
      b i + H x i + f.derivative.eval (rfForm l x) * l i
    rw [hshape, map_add, rf_aeval_pd, rfLin_pd, map_add, hqg, map_mul,
      rf_eval_aeval, rfLin_eval, eval_C]
  obtain ⟨a, ha⟩ := qc_slice e
  obtain ⟨v, hv⟩ := rf_direction _ a ha H hs l b f.derivative hg hgrad
  obtain ⟨E, hE⟩ := qc_rectify _ v hv
  exact qc_descend (e.trans E) hE

namespace SliceResidue

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hz : P = ⊥
  · subst P
    apply le_antisymm _ bot_le
    intro x hx
    have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    change x = 0
    omega
  · have hm : P.IsMaximal := hP.isMaximal_of_ne_bot hz
    exact le_antisymm (sInf_le (show P ≤ P ∧ P.IsMaximal from ⟨le_rfl, hm⟩))
      Ideal.le_jacobson

theorem finite_field_of_finite_type_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  letI : IsJacobsonRing ℤ := int_jacobson
  letI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ringChar K ≠ 0 := by
    intro hz
    haveI : CharP K 0 := hz ▸ ringChar.charP K
    haveI : CharZero K := CharP.charP_to_charZero K
    have hm : (Ideal.under ℤ (⊥ : Ideal K)).IsMaximal :=
      Ideal.IsMaximal.under ℤ ⊥
    have he : Ideal.under ℤ (⊥ : Ideal K) = ⊥ := by
      ext z
      change ((z : K) = 0) ↔ z = 0
      exact Int.cast_eq_zero
    rw [he] at hm
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hm)
  letI : NeZero (ringChar K) := ⟨hn⟩
  letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K _
  letI : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem exists_finite_reduction (B : Type) [CommRing B] [Nontrivial B]
    [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nonempty (B →+* K) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  letI := hI
  let K := B ⧸ I
  let fK : Field K := Ideal.Quotient.field I
  letI : Field K := fK
  have hft : Algebra.FiniteType ℤ K :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ I) (Ideal.Quotient.mkₐ_surjective ℤ I)
  have hfin : Finite K := @finite_field_of_finite_type_int K fK hft
  exact ⟨K, fK, hfin, ⟨Ideal.Quotient.mk I⟩⟩

theorem exists_odd_reduction (B : Subalgebra ℤ ℂ) (hB : B.FG) (hh : (2 : ℂ)⁻¹ ∈ B) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : B →+* K), (2 : K) ≠ 0 := by
  letI : Algebra.FiniteType ℤ B := B.fg_iff_finiteType.mp hB
  obtain ⟨K, fK, _, ⟨f⟩⟩ := exists_finite_reduction B
  refine ⟨K, fK, inferInstance, f, ?_⟩
  have he : (2 : B) * (⟨(2 : ℂ)⁻¹, hh⟩ : B) = 1 := by
    apply Subtype.ext
    change (2 : ℂ) * 2⁻¹ = 1
    norm_num
  have hf := congrArg f he
  rw [map_mul, map_ofNat, map_one] at hf
  intro hz
  simp [hz] at hf

end SliceResidue

namespace SliceSpread

open MvPolynomial

private noncomputable def shift {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) (j : R →ₐ[ℂ] S) (h : S) :
    R →ₐ[ℂ] S :=
  (Polynomial.eval₂AlgHom ((j.comp e.toAlgHom).comp Polynomial.CAlgHom)
    (j (e Polynomial.X) + h) (fun _ => Commute.all _ _)).comp e.symm.toAlgHom

private theorem cylinder_ext {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) {f g : R →ₐ[ℂ] S}
    (hC : ∀ a, f (e (Polynomial.C a)) = g (e (Polynomial.C a)))
    (hX : f (e Polynomial.X) = g (e Polynomial.X)) : f = g := by
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext hC
    · exact hX
  apply AlgHom.ext
  intro r
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    DFunLike.congr_fun he (e.symm r)

set_option maxHeartbeats 1600000 in
theorem cylinder_translation_certificate {ι A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) :
    ∃ E : MvPolynomial (Option ι) ℂ ≃ₐ[ℂ] MvPolynomial (Option ι) ℂ,
      E (X none) = X none ∧
      E (rename some (e Polynomial.X)) = rename some (e Polynomial.X) + X none := by
  let R := MvPolynomial ι ℂ
  let W := MvPolynomial (Option ι) ℂ
  let j : R →ₐ[ℂ] W := rename some
  let T : W := X none
  let F (h : W) : W →ₐ[ℂ] W :=
    aeval fun o : Option ι => o.elim T (fun i => shift e j h (X i))
  have F0 (h : W) : F h T = T := MvPolynomial.aeval_X _ _
  have Fj (h : W) : (F h).comp j = shift e j h := by
    apply MvPolynomial.algHom_ext
    intro i
    change F h (rename some (X i)) = _
    rw [rename_X]
    exact MvPolynomial.aeval_X _ _
  have fixC (h : W) (a : A) :
      F h (j (e (Polynomial.C a))) = j (e (Polynomial.C a)) := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have moveX (h : W) : F h (j (e Polynomial.X)) = j (e Polynomial.X) + h := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have cancel (h k : W) (hh : F h k + h = 0) :
      (F h).comp (F k) = AlgHom.id ℂ W := by
    have hc : ((F h).comp (F k)).comp j = j := by
      apply cylinder_ext e
      · intro a
        change F h (F k (j (e (Polynomial.C a)))) = _
        rw [fixC, fixC]
      · change F h (F k (j (e Polynomial.X))) = _
        rw [moveX, map_add, moveX]
        linear_combination hh
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none =>
      change F h (F k T) = T
      rw [F0, F0]
    | some i =>
      have hi : F h (F k (j (X i))) = j (X i) := DFunLike.congr_fun hc (X i)
      have hj : j (X i) = X (some i) := rename_X some i
      rw [hj] at hi
      exact hi
  exact ⟨AlgEquiv.ofAlgHom (F T) (F (-T))
    (cancel T (-T) (by rw [map_neg, F0, neg_add_cancel]))
    (cancel (-T) T (by rw [F0, add_neg_cancel])), F0 T, moveX T⟩

private def Cert {κ R : Type} [CommRing R]
    (u v : κ → MvPolynomial κ R) (s t : MvPolynomial κ R) : Prop :=
  (∀ i, bind₁ u (v i) = X i) ∧ (∀ i, bind₁ v (u i) = X i) ∧
    bind₁ u t = t ∧ bind₁ u s = s + t

private theorem cert_iff {κ R : Type} [CommRing R] (s t : MvPolynomial κ R) :
    (∃ E : MvPolynomial κ R ≃ₐ[R] MvPolynomial κ R, E t = t ∧ E s = s + t) ↔
      ∃ u v, Cert u v s t := by
  constructor
  · rintro ⟨E, ht, hs⟩
    have he (D : MvPolynomial κ R ≃ₐ[R] MvPolynomial κ R) :
        bind₁ (fun i => D (X i)) = D.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X _ _
    refine ⟨fun i => E (X i), fun i => E.symm (X i), ?_⟩
    unfold Cert
    rw [he E, he E.symm]
    exact ⟨fun i => E.apply_symm_apply _, fun i => E.symm_apply_apply _, ht, hs⟩
  · rintro ⟨u, v, huv, hvu, ht, hs⟩
    have comp_id (a b : κ → MvPolynomial κ R) (hab : ∀ i, bind₁ a (b i) = X i) :
        (bind₁ a).comp (bind₁ b) = AlgHom.id R _ := by
      apply MvPolynomial.algHom_ext
      intro i
      change bind₁ a (bind₁ b (X i)) = X i
      rw [show bind₁ b (X i) = b i from MvPolynomial.aeval_X _ _, hab]
    exact ⟨AlgEquiv.ofAlgHom (bind₁ u) (bind₁ v) (comp_id u v huv) (comp_id v u hvu), ht, hs⟩

private theorem cert_map {κ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {u v : κ → MvPolynomial κ R} {s t : MvPolynomial κ R} (h : Cert u v s t) :
    Cert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₁ i)
  · simpa only [map_bind₁, map_X] using congrArg (map f) (h₂ i)
  · simpa only [map_bind₁] using congrArg (map f) h₃
  · simpa only [map_bind₁, map_add] using congrArg (map f) h₄

private theorem cert_reflect {κ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {u v : κ → MvPolynomial κ R} {s t : MvPolynomial κ R}
    (h : Cert (fun i => map f (u i)) (fun i => map f (v i)) (map f s) (map f t)) :
    Cert u v s t := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hi := MvPolynomial.map_injective (σ := κ) f hf
  refine ⟨fun i => hi ?_, fun i => hi ?_, hi ?_, hi ?_⟩
  · simpa only [map_bind₁, map_X] using h₁ i
  · simpa only [map_bind₁, map_X] using h₂ i
  · simpa only [map_bind₁] using h₃
  · simpa only [map_bind₁, map_add] using h₄

private theorem finite_coeff_model {ι J : Type} [Fintype J]
    (p : J → MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧
      ∃ q : J → MvPolynomial ι B, ∀ j, map B.val.toRingHom (q j) = p j := by
  classical
  let D := extra ∪ Finset.univ.biUnion (fun j => (p j).coeffs)
  let B := Algebra.adjoin ℤ (↑D : Set ℂ)
  have inc (a : ℂ) (ha : a ∈ D) : a ∈ B := Algebra.subset_adjoin ha
  have lift (j : J) : p j ∈ Set.range (map (σ := ι) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact ⟨⟨a, inc a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, ha⟩))⟩, rfl⟩
  choose q hq using lift
  exact ⟨B, ⟨D, rfl⟩, fun a ha => inc a (Finset.mem_union_left _ ha), q, hq⟩

private theorem map_some {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial ι R) :
    map f (rename some p) = rename some (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [rename_C, map_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, rename_X, map_X, hp]

theorem cylinder_translation_spreads {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧ (2 : ℂ)⁻¹ ∈ B ∧
      ∃ p : MvPolynomial ι B, map B.val.toRingHom p = e Polynomial.X ∧
        ∀ (K : Type) [CommRing K] (f : B →+* K),
          ∃ E : MvPolynomial (Option ι) K ≃ₐ[K] MvPolynomial (Option ι) K,
            E (X none) = X none ∧
            E (rename some (map f p)) = rename some (map f p) + X none := by
  classical
  let s := e Polynomial.X
  obtain ⟨u, v, huv⟩ := (cert_iff (rename some s) (X none)).mp
    (cylinder_translation_certificate e)
  let D := insert (2 : ℂ)⁻¹ (extra ∪ s.coeffs)
  let a : Option ι ⊕ Option ι → MvPolynomial (Option ι) ℂ := Sum.elim u v
  obtain ⟨B, hB, hD, b, hb⟩ := finite_coeff_model a D
  have hmem : s ∈ Set.range (map (σ := ι) B.val.toRingHom) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, hD c (Finset.mem_insert_of_mem (Finset.mem_union_right _ hc))⟩, rfl⟩
  obtain ⟨p, hp⟩ := hmem
  let U (i : Option ι) := b (.inl i)
  let V (i : Option ι) := b (.inr i)
  have hu : (fun i => map B.val.toRingHom (U i)) = u := funext fun i => hb (.inl i)
  have hv : (fun i => map B.val.toRingHom (V i)) = v := funext fun i => hb (.inr i)
  have hm : Cert U V (rename some p) (X none) := by
    apply cert_reflect B.val.toRingHom Subtype.val_injective
    rw [hu, hv, map_some, hp, map_X]
    exact huv
  refine ⟨B, hB, fun c hc => hD c (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc)),
    hD _ (Finset.mem_insert_self _ _), p, hp, ?_⟩
  intro K _ f
  apply (cert_iff _ _).mpr
  refine ⟨fun i => map f (U i), fun i => map f (V i), ?_⟩
  simpa only [map_some, map_X] using cert_map f hm

private noncomputable def pull {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (i : ι) : K :=
  aeval x (F (X i))

private theorem pull_eval {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (p : MvPolynomial ι K) :
    aeval (pull F x) p = aeval x (F p) := by
  have he : aeval (pull F x) = (aeval x).comp F := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X _ _
  exact DFunLike.congr_fun he p

theorem uniform_of_translation_certificate {ι K : Type} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (s : MvPolynomial ι K)
    (E : MvPolynomial (Option ι) K ≃ₐ[K] MvPolynomial (Option ι) K)
    (hfix : E (X none) = X none)
    (hmove : E (rename some s) = rename some s + X none) (c : K) :
    (∑ x : ι → K, if aeval x s = c then (1 : ℕ) else 0) =
      ∑ x : ι → K, if aeval x s = 0 then 1 else 0 := by
  classical
  let W := MvPolynomial (Option ι) K
  let ins (x : ι → K) (o : Option ι) : K := o.elim c x
  let L (F : W →ₐ[K] W) (x : ι → K) (i : ι) := pull F (ins x) (some i)
  have extend (F : W →ₐ[K] W) (hF : F (X none) = X none) (x : ι → K) :
      ins (L F x) = pull F (ins x) := by
    funext o
    cases o with
    | none =>
      change c = aeval (ins x) (F (X none))
      rw [hF, aeval_X]
      rfl
    | some i => rfl
  have inv (D : W ≃ₐ[K] W) (hD : D (X none) = X none) (x : ι → K) :
      L D.symm.toAlgHom (L D.toAlgHom x) = x := by
    funext i
    change aeval (ins (L D.toAlgHom x)) (D.symm (X (some i))) = x i
    rw [extend D.toAlgHom hD, pull_eval]
    change aeval (ins x) (D (D.symm (X (some i)))) = x i
    rw [D.apply_symm_apply, aeval_X]
    rfl
  have hfix' : E.symm (X none) = X none := by
    apply E.injective
    rw [E.apply_symm_apply, hfix]
  let b : (ι → K) ≃ (ι → K) :=
    ⟨L E.toAlgHom, L E.symm.toAlgHom, inv E hfix, inv E.symm hfix'⟩
  have ren (x : ι → K) : aeval (ins x) (rename some s) = aeval x s := by
    have he : (aeval (R := K) (ins x)).comp (rename (R := K) (some : ι → Option ι)) =
        aeval (R := K) x := by
      apply MvPolynomial.algHom_ext
      intro i
      change aeval (ins x) (rename some (X i : MvPolynomial ι K)) = aeval x (X i : MvPolynomial ι K)
      rw [rename_X, aeval_X, aeval_X]
      rfl
    exact DFunLike.congr_fun he s
  have move (x : ι → K) : aeval (b x) s = aeval x s + c := by
    calc
      _ = aeval (ins (L E.toAlgHom x)) (rename some s) := (ren _).symm
      _ = aeval x s + c := by
        rw [extend E.toAlgHom hfix, pull_eval]
        change aeval (ins x) (E (rename some s)) = _
        rw [hmove, map_add, ren, aeval_X]
        rfl
  calc
    _ = ∑ x : ι → K, if aeval (b x) s = c then 1 else 0 :=
      (Equiv.sum_comp b (fun x => if aeval x s = c then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [move, add_eq_right]

theorem cylinder_uniform_spread {ι A : Type} [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) (extra : Finset ℂ) :
    ∃ B : Subalgebra ℤ ℂ, B.FG ∧ (∀ a ∈ extra, a ∈ B) ∧ (2 : ℂ)⁻¹ ∈ B ∧
      ∃ p : MvPolynomial ι B, map B.val.toRingHom p = e Polynomial.X ∧
        (∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : B →+* K), (2 : K) ≠ 0) ∧
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : B →+* K) (c : K),
          (∑ x : ι → K, if aeval x (map f p) = c then (1 : ℕ) else 0) =
            ∑ x : ι → K, if aeval x (map f p) = 0 then 1 else 0 := by
  obtain ⟨B, hB, he, hh, p, hp, hcert⟩ := cylinder_translation_spreads e extra
  refine ⟨B, hB, he, hh, p, hp, SliceResidue.exists_odd_reduction B hB hh, ?_⟩
  intro K _ _ _ f c
  obtain ⟨E, hfix, hmove⟩ := hcert K f
  exact uniform_of_translation_certificate (map f p) E hfix hmove c

end SliceSpread



end Problem
