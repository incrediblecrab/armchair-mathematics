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

namespace TranslationDescent
open Polynomial
variable {A : Type} [CommRing A] [Algebra ℂ A]

def Bound (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Prop :=
  (∀ a : A, (D (Polynomial.C a)).natDegree ≤ d) ∧ (D Polynomial.X).natDegree ≤ d + 1

theorem scalar_zero (D : Derivation ℂ A[X] A[X]) (c : ℂ) :
    D (Polynomial.C (algebraMap ℂ A c)) = 0 :=
  Derivation.map_algebraMap D c

theorem exists_bound [Algebra.FiniteType ℂ A] (D : Derivation ℂ A[X] A[X]) :
    ∃ d, Bound D d := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let d := max (s.sup fun a => (D (Polynomial.C a)).natDegree) (D Polynomial.X).natDegree
  refine ⟨d, ?_, (le_max_right _ _).trans (Nat.le_succ d)⟩
  intro a
  have ha : a ∈ Algebra.adjoin ℂ (s : Set A) := by rw [hs]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact (Finset.le_sup (f := fun a => (D (Polynomial.C a)).natDegree) hx).trans (le_max_left _ _)
  | algebraMap c => simp [scalar_zero]
  | add x y _ _ hx hy =>
    simpa only [map_add] using (natDegree_add_le (D (Polynomial.C x)) (D (Polynomial.C y))).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    exact (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simpa using hy))
      (natDegree_mul_le.trans (by simpa using hx)))

noncomputable def base (D : Derivation ℂ A[X] A[X]) (d : ℕ) : Derivation ℂ A A :=
  Derivation.mk'
    { toFun := fun a => (D (Polynomial.C a)).coeff d
      map_add' := by intro a b; simp
      map_smul' := by
        intro c a
        change (D (Polynomial.C (c • a))).coeff d = c • (D (Polynomial.C a)).coeff d
        simp only [Algebra.smul_def, map_mul]
        simp only [Derivation.leibniz, smul_eq_mul, scalar_zero, mul_zero, add_zero,
          Polynomial.coeff_C_mul] }
    (by intro a b; simp [Derivation.leibniz, smul_eq_mul])

theorem base_apply (D : Derivation ℂ A[X] A[X]) (d : ℕ) (a : A) :
    base D d a = (D (Polynomial.C a)).coeff d := rfl

variable [IsDomain A]

theorem top_monomial (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (a : A) (k : ℕ) :
    (D (Polynomial.C a * Polynomial.X ^ k)).natDegree ≤ k + d ∧
    (D (Polynomial.C a * Polynomial.X ^ k)).coeff (k+d) =
      base D d a + (k:A) * a * (D Polynomial.X).coeff (d+1) := by
  induction k with
  | zero => simpa [base_apply] using h.1 a
  | succ k ih =>
    let m : A[X] := Polynomial.C a * Polynomial.X^k
    have hm : m.natDegree ≤ k := natDegree_mul_le.trans (by simp)
    have hmc : m.coeff k = a := by simp [m]
    have he : D (Polynomial.C a * Polynomial.X^(k+1)) = Polynomial.X * D m + m * D Polynomial.X := by
      rw [pow_succ, ← mul_assoc, Derivation.leibniz]
      exact add_comm _ _
    have hx : (Polynomial.X : A[X]).natDegree ≤ 1 := natDegree_X_le
    obtain ⟨hb, hc⟩ := ih
    change (D m).natDegree ≤ k+d at hb
    change (D m).coeff (k+d) = _ at hc
    have hw := h.2
    rw [he]
    constructor
    · exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    · have h₁ := coeff_mul_add_eq_of_natDegree_le hx hb
      have h₂ := coeff_mul_add_eq_of_natDegree_le hm hw
      rw [coeff_add, show k+1+d = 1+(k+d) by omega, h₁,
        show 1+(k+d) = k+(d+1) by omega, h₂, hmc, coeff_X_one, one_mul, hc, Nat.cast_succ]
      ring

theorem top_step (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) :
    (D p).natDegree ≤ k+d ∧ (D p).coeff (k+d) =
      base D d (p.coeff k) + (k:A) * p.coeff k * (D Polynomial.X).coeff (d+1) := by
  refine induction_with_natDegree_le (fun q => (D q).natDegree ≤ k+d ∧
    (D q).coeff (k+d) = base D d (q.coeff k) + (k:A) * q.coeff k * (D Polynomial.X).coeff (d+1))
    k ?_ ?_ ?_ p hp
  · simp
  · intro j a ha hj
    obtain ⟨hb, hc⟩ := top_monomial D h a j
    rcases hj.eq_or_lt with rfl | hj
    · simpa using And.intro hb hc
    · have hm : (Polynomial.C a * Polynomial.X^j).natDegree ≤ j := natDegree_mul_le.trans (by simp)
      refine ⟨by omega, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (p := Polynomial.C a * Polynomial.X^j) (hm.trans_lt hj),
        coeff_eq_zero_of_natDegree_lt (p := D (Polynomial.C a * Polynomial.X^j)) (by omega)]
      simp
  · intro f g _ _ hf hg
    obtain ⟨bf, cf⟩ := hf
    obtain ⟨bg, cg⟩ := hg
    simp only [map_add, coeff_add, cf, cg, map_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le bf bg), by ring⟩

def step (E : Derivation ℂ A A) (b : A) (k : ℕ) (a : A) : A := E a + (k:A)*a*b

def jet (E : Derivation ℂ A A) (b : A) (d k : ℕ) (a : A) : ℕ → A
  | 0 => a
  | r+1 => step E b (k+r*d) (jet E b d k a r)

theorem jet_coeff (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (k : ℕ) (p : A[X]) (hp : p.natDegree ≤ k) (r : ℕ) :
    (D^[r] p).natDegree ≤ k+r*d ∧ (D^[r] p).coeff (k+r*d) =
      jet (base D d) ((D Polynomial.X).coeff (d+1)) d k (p.coeff k) r := by
  induction r with
  | zero => simpa [jet] using hp
  | succ r ih =>
    have H := top_step D h (k+r*d) (D^[r] p) ih.1
    rw [ih.2] at H
    simpa only [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc, jet, step] using H

theorem jet_nil (D : Derivation ℂ A[X] A[X]) {d : ℕ} (h : Bound D d)
    (hn : ∀ p : A[X], ∃ r : ℕ, D^[r] p = 0) (k : ℕ) (a : A) :
    ∃ r, jet (base D d) ((D Polynomial.X).coeff (d+1)) d k a r = 0 := by
  let p := Polynomial.C a * Polynomial.X ^ k
  obtain ⟨r, hr⟩ := hn p
  have H := (jet_coeff D h k p (natDegree_mul_le.trans (by simp)) r).2.symm
  rw [hr] at H
  exact ⟨r, by simpa [p] using H⟩

section Jets
variable (E : Derivation ℂ A A) (b : A) (d : ℕ)

theorem jet_tail (k : ℕ) (a : A) (r : ℕ) :
    jet E b d (k+d) (step E b k a) r = jet E b d k a (r+1) := by
  induction r with
  | zero => simp [jet]
  | succ r ih =>
    change step E b (k+d+r*d) _ = step E b (k+(r+1)*d) _
    rw [ih, Nat.succ_mul, show k+d+r*d = k+(r*d+d) by omega]

theorem jet_add (k : ℕ) (a c : A) (r : ℕ) :
    jet E b d k (a+c) r = jet E b d k a r + jet E b d k c r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [jet, ih, step, map_add]; ring

theorem jet_zero (k r : ℕ) : jet E b d k 0 r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [jet, step, ih]

theorem jet_mul_next (k l : ℕ) (x y : A) (r : ℕ) :
    jet E b d (k+l) (x*y) (r+1) =
      jet E b d (k+d+l) (step E b k x * y) r +
      jet E b d (k+(l+d)) (x * step E b l y) r := by
  have hs : step E b (k+l) (x*y) = step E b k x * y + x * step E b l y := by
    simp only [step, Derivation.leibniz, smul_eq_mul, Nat.cast_add]
    ring
  rw [← jet_tail, hs, jet_add, show k+d+l = k+l+d by omega, Nat.add_assoc]

theorem fixed_left (k l : ℕ) (x y : A) (hx : step E b k x = 0) (r : ℕ) :
    jet E b d (k+l) (x*y) r = x * jet E b d l y r := by
  induction r generalizing l y with
  | zero => rfl
  | succ r ih =>
    rw [jet_mul_next, hx, zero_mul, jet_zero, zero_add, ih, jet_tail]

theorem endpoint (k l : ℕ) (x y : A) (m n : ℕ)
    (hx : jet E b d k x (m+1) = 0) (hy : jet E b d l y (n+1) = 0) :
    jet E b d (k+l) (x*y) (m+n) =
      ((m+n).choose m : A) * jet E b d k x m * jet E b d l y n := by
  cases m with
  | zero =>
    have h := fixed_left E b d k l x y (by simpa [jet] using hx) n
    simpa [jet] using h
  | succ m =>
    cases n with
    | zero =>
      have h := fixed_left E b d l k y x (by simpa [jet] using hy) (m+1)
      rw [Nat.add_comm l k, mul_comm y x] at h
      simpa [jet, mul_comm] using h
    | succ n =>
      have h₁ := endpoint (k+d) l (step E b k x) y m (n+1) (by rwa [jet_tail]) hy
      have h₂ := endpoint k (l+d) x (step E b l y) (m+1) n hx (by rwa [jet_tail])
      rw [jet_tail, show m+(n+1) = m+1+n by omega] at h₁
      rw [jet_tail] at h₂
      rw [show m+1+(n+1) = (m+1+n)+1 by omega, jet_mul_next, h₁, h₂,
        Nat.choose_succ_succ, Nat.cast_add]
      ring
termination_by m+n
decreasing_by all_goals omega

theorem last_jet (k : ℕ) (x : A) (hx : x ≠ 0) (hn : ∃ r, jet E b d k x r = 0) :
    ∃ m, jet E b d k x m ≠ 0 ∧ jet E b d k x (m+1) = 0 := by
  classical
  have H := Nat.find_spec hn
  cases he : Nat.find hn with
  | zero => rw [he] at H; exact (hx H).elim
  | succ m =>
    exact ⟨m, Nat.find_min hn (by omega), by rwa [← he]⟩

theorem zero_later (k : ℕ) (x : A) {m : ℕ} (hm : jet E b d k x m = 0)
    (r : ℕ) (hr : m ≤ r) : jet E b d k x r = 0 := by
  induction r, hr using Nat.le_induction with
  | base => exact hm
  | succ i hi ih => simp [jet, ih, step]

theorem vertical_zero [CharZero A] (hn : ∀ k x, ∃ r, jet E b d k x r = 0) : b = 0 := by
  by_contra hb
  obtain ⟨m, hm, hm'⟩ := last_jet E b d 1 1 one_ne_zero (hn 1 1)
  obtain ⟨n, hn₀, hn'⟩ := last_jet E b d d b hb (hn d b)
  have he := endpoint E b d 1 d 1 b m n hm' hn'
  have hc : ((m+n).choose m : A) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ m+n)).ne'
  have hne := he.trans_ne (mul_ne_zero (mul_ne_zero hc hm) hn₀)
  rw [one_mul] at hne
  have ht := jet_tail E b d 1 (1:A) (m+n)
  have hs : step E b 1 (1:A) = b := by simp [step]
  rw [hs] at ht
  exact hne (ht.trans (zero_later E b d 1 1 hm' _ (by omega)))

end Jets

theorem jet_horizontal (E : Derivation ℂ A A) (d k : ℕ) (a : A) (r : ℕ) :
    jet E 0 d k a r = E^[r] a := by
  induction r with
  | zero => rfl
  | succ r ih => simp [jet, step, ih, Function.iterate_succ_apply']

theorem descend [Algebra.FiniteType ℂ A] [CharZero A] (D : Derivation ℂ A[X] A[X])
    (hn : ∀ p : A[X], ∃ r : ℕ, D^[r] p = 0)
    (hm : ∃ a : A, D (Polynomial.C a) ≠ 0) :
    ∃ d, Bound D d ∧ (D Polynomial.X).coeff (d+1) = 0 ∧
      (∃ a : A, base D d a ≠ 0) ∧ (∀ a : A, ∃ r : ℕ, (base D d)^[r] a = 0) := by
  classical
  let d := Nat.find (exists_bound D)
  have hd : Bound D d := Nat.find_spec (exists_bound D)
  have hj := jet_nil D hd hn
  have hv := vertical_zero _ _ d hj
  refine ⟨d, hd, hv, ?_, ?_⟩
  · by_contra! hz
    by_cases h0 : d = 0
    · obtain ⟨a, ha⟩ := hm
      apply ha
      ext i
      by_cases hi : i = d
      · subst i; simpa only [Polynomial.coeff_zero, base_apply] using hz a
      · simpa only [Polynomial.coeff_zero] using coeff_eq_zero_of_natDegree_lt
          (p := D (Polynomial.C a)) ((hd.1 a).trans_lt (by omega))
    · have hx := (D Polynomial.X).natDegree_le_pred hd.2 hv
      have hl : Bound D (d-1) := ⟨fun a => (D (Polynomial.C a)).natDegree_le_pred (hd.1 a) (hz a),
        by omega⟩
      have hmin : d ≤ d-1 := Nat.find_min' (exists_bound D) hl
      omega
  · intro a
    obtain ⟨r, hr⟩ := hj 0 a
    rw [hv, jet_horizontal] at hr
    exact ⟨r, hr⟩

theorem commute_base (D F : Derivation ℂ A[X] A[X]) {d f : ℕ}
    (hd : Bound D d) (hf : Bound F f)
    (vd : (D Polynomial.X).coeff (d+1) = 0) (vf : (F Polynomial.X).coeff (f+1) = 0)
    (hc : Function.Commute D F) : Function.Commute (base D d) (base F f) := by
  intro a
  have h₁ := (top_step D hd f (F (Polynomial.C a)) (hf.1 a)).2
  have h₂ := (top_step F hf d (D (Polynomial.C a)) (hd.1 a)).2
  rw [vd, mul_zero, add_zero, hc, Nat.add_comm f d] at h₁
  rw [vf, mul_zero, add_zero] at h₂
  exact h₁.symm.trans h₂

omit [IsDomain A] in
theorem preslice (E : Derivation ℂ A A)
    (hn : ∀ a : A, ∃ r : ℕ, E^[r] a = 0) (hm : ∃ a : A, E a ≠ 0) :
    ∃ b : A, E b ≠ 0 ∧ E (E b) = 0 := by
  classical
  obtain ⟨x, hx⟩ := hm
  have he (r : ℕ) : E (E^[r] x) = E^[r] (E x) :=
    (Function.iterate_succ_apply' (E : A → A) r x).symm.trans
      (Function.iterate_succ_apply (E : A → A) r x)
  have h := hn (E x)
  have hh := Nat.find_spec h
  cases eq : Nat.find h with
  | zero => rw [eq] at hh; exact (hx hh).elim
  | succ m =>
    have h₀ : E^[m] (E x) ≠ 0 := Nat.find_min h (by omega)
    rw [eq, Function.iterate_succ_apply'] at hh
    exact ⟨E^[m] x, (he m).trans_ne h₀, by rw [he m]; exact hh⟩

omit [IsDomain A] in
theorem slice_of_scalar_kernel (E : Derivation ℂ A A)
    (hn : ∀ a : A, ∃ r : ℕ, E^[r] a = 0) (hm : ∃ a : A, E a ≠ 0)
    (hk : ∀ a : A, E a = 0 → ∃ c : ℂ, algebraMap ℂ A c = a) :
    ∃ t : A, E t = 1 := by
  obtain ⟨b, hb, hb'⟩ := preslice E hn hm
  obtain ⟨c, hc⟩ := hk (E b) hb'
  have hc' : c ≠ 0 := by
    intro he
    apply hb
    rw [← hc, he, map_zero]
  refine ⟨c⁻¹ • b, ?_⟩
  change E.toLinearMap (c⁻¹ • b) = 1
  rw [map_smul]
  change c⁻¹ • E b = 1
  rw [Algebra.smul_def, ← hc, ← map_mul, inv_mul_cancel₀ hc', map_one]

end TranslationDescent



end Problem
