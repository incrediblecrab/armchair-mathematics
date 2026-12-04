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

open MvPolynomial

namespace Multisection
noncomputable section

abbrev S (n : ℕ) := MvPolynomial (Fin n) ℂ

theorem two_mul_half {n : ℕ} : (2 : S n) * C ((2 : ℂ)⁻¹) = 1 := by
  have hc : (C (2 : ℂ) : S n) = 2 := by
    simpa only [Nat.cast_ofNat] using (map_natCast (C : ℂ →+* S n) 2)
  rw [← hc, ← map_mul]
  norm_num

def squareAt {n : ℕ} (i : Fin n) : S n →ₐ[ℂ] S n :=
  aeval fun j => if j = i then X j ^ 2 else X j

theorem squareAt_X {n : ℕ} (i j : Fin n) :
    squareAt i (X j) = if j = i then X j ^ 2 else X j := aeval_X _ _

set_option maxHeartbeats 2000000 in
theorem squareAt_injective {n : ℕ} (i : Fin n) : Function.Injective (squareAt i) := by
  classical
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x i) (by decide : 0 < 2)
  let y : Fin n → ℂ := Function.update x i z
  let E (v : Fin n → ℂ) : S n →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  have EX (v : Fin n → ℂ) (j : Fin n) : E v (X j) = v j := aeval_X _ _
  have he : (E y).comp (squareAt i) = E x := by
    apply MvPolynomial.algHom_ext
    intro j
    change E y (squareAt i (X j)) = E x (X j)
    by_cases h : j = i
    · subst j
      rw [squareAt_X, if_pos rfl, map_pow, EX, EX]
      simpa only [y, Function.update_self] using hz
    · rw [squareAt_X, if_neg h, EX, EX]
      exact Function.update_of_ne h _ _
  have he' (r : S n) : E y (squareAt i r) = E x r := DFunLike.congr_fun he r
  change E x p = E x q
  exact (he' p).symm.trans ((congrArg (E y) hpq).trans (he' q))

theorem squareAt_normal {n : ℕ} (i : Fin n) (p : S n) :
    ∃ a b : S n, p = squareAt i a + squareAt i b * X i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, by simp [show squareAt i (C c) = C c from (squareAt i).commutes c]⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, b, rfl⟩ := hp
    by_cases h : j = i
    · subst j
      exact ⟨b * X i, a, by simp [squareAt_X]; ring⟩
    · exact ⟨a * X j, b * X j, by simp [squareAt_X, h]; ring⟩

theorem fixed_iff_square {n : ℕ} (i : Fin n) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j = i then -X j else X j) (p : S n) :
    s p = p ↔ p ∈ (squareAt i).range := by
  have he : s.comp (squareAt i) = squareAt i := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [AlgHom.comp_apply, squareAt_X, h, hs]
  have hfix (a : S n) : s (squareAt i a) = squareAt i a := DFunLike.congr_fun he a
  constructor
  · intro h
    obtain ⟨a, b, hp⟩ := squareAt_normal i p
    rw [hp, map_add, map_mul, hfix, hfix, hs, if_pos rfl] at h
    have hh := add_left_cancel h
    have hz : (2 : S n) * (squareAt i b * X i) = 0 := by linear_combination -hh
    have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨a, ?_⟩
    change squareAt i a = p
    rw [hp, hz', add_zero]
  · rintro ⟨a, rfl⟩
    exact hfix a

theorem difference_ideal {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (t : S n) (s : S n →ₐ[ℂ] S n)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (hsc : ∀ a, s (c a) = c a) (hst : s t = -t) :
    Ideal.span (Set.range fun p => s p - p) = Ideal.span ({t} : Set (S n)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    obtain ⟨a,b,h⟩ := hn p
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-(c b + c b), ?_⟩
    rw [h, map_add, map_mul, hsc, hsc, hst]
    ring
  · apply Ideal.span_le.mpr
    intro x hx
    have hxt : x = t := hx
    let u : S n := C ((2 : ℂ)⁻¹)
    have hu : (2 : S n) * u = 1 := two_mul_half
    have hsu : s u = u := s.commutes _
    apply Ideal.subset_span
    refine ⟨-(u*t), ?_⟩
    change s (-(u*t)) - -(u*t) = x
    rw [hxt, map_neg, map_mul, hsu, hst]
    linear_combination t * hu

theorem unique_negative {n : ℕ} (N : Finset (Fin n)) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j)
    (t : S n) (ht : s t = -t) (hd : ∀ j ∈ N, t ∣ X j) :
    ∀ i ∈ N, ∀ j ∈ N, j = i := by
  have he : (aeval (0 : Fin n → ℂ)).comp s = aeval (0 : Fin n → ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j ∈ N <;> simp [AlgHom.comp_apply, hs, h]
  have h0 := DFunLike.congr_fun he t
  change aeval (0 : Fin n → ℂ) (s t) = aeval (0 : Fin n → ℂ) t at h0
  rw [ht, map_neg] at h0
  have ht0 : aeval (0 : Fin n → ℂ) t = 0 := by linear_combination -h0 / 2
  let L := fun (k : Fin n) (p : S n) => aeval (0 : Fin n → ℂ) (pderiv k p)
  have hL (k : Fin n) (p : S n) :
      L k (t * p) = (aeval (0 : Fin n → ℂ) p) * L k t := by
    simp only [L, Derivation.leibniz, smul_eq_mul, map_add, map_mul, ht0, zero_mul,
      zero_add]
  have hX (k l : Fin n) : L k (X l) = if l = k then 1 else 0 := by
    by_cases h : l = k <;> simp [L, pderiv_X, h]
  intro i hi j hj
  by_contra hji
  obtain ⟨b, hb⟩ := hd i hi
  obtain ⟨c, hc⟩ := hd j hj
  have h₁ := congrArg (L i) hb
  have h₂ := congrArg (L j) hb
  have h₃ := congrArg (L j) hc
  rw [hX, if_pos rfl, hL] at h₁ h₃
  rw [hX, if_neg (Ne.symm hji), hL] at h₂
  rcases mul_eq_zero.mp h₂.symm with hb0 | htj
  · simp [hb0] at h₁
  · simp [htj] at h₃

theorem diagonal_descent {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (hc : Function.Injective c)
    (t : S n) (ht : t ≠ 0)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (s : S n →ₐ[ℂ] S n) (hsc : ∀ a, s (c a) = c a) (hst : s t = -t)
    (N : Finset (Fin n)) (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  have h2 : (2 : S n) ≠ 0 := by norm_num
  have hfix (p : S n) : s p = p ↔ p ∈ c.range := by
    constructor
    · obtain ⟨a, b, rfl⟩ := hn p
      intro h
      rw [map_add, map_mul, hsc, hsc, hst] at h
      have hh : (2 : S n) * (c b * t) = 0 := by linear_combination -h
      have hz := (mul_eq_zero.mp hh).resolve_left h2
      refine ⟨a, ?_⟩
      change c a = c a + c b * t
      rw [hz, add_zero]
    · rintro ⟨a, rfl⟩
      exact hsc a
  have hd (j : Fin n) (hj : j ∈ N) : t ∣ X j := by
    obtain ⟨a, b, hab⟩ := hn (X j)
    have h := hs j
    rw [if_pos hj, hab, map_add, map_mul, hsc, hsc, hst] at h
    have hh : (2 : S n) * c a = 0 := by linear_combination h
    have hz := (mul_eq_zero.mp hh).resolve_left h2
    exact ⟨c b, by rw [hab, hz, zero_add, mul_comm]⟩
  obtain ⟨i, hi⟩ : ∃ j, j ∈ N := by
    by_contra hem
    have hh (j : Fin n) : j ∉ N := fun hj => hem ⟨j,hj⟩
    have he : s = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [hs, hh]
    have hn' : t = -t := by simpa [he] using hst
    have hz : (2 : S n) * t = 0 := by linear_combination hn'
    exact ht ((mul_eq_zero.mp hz).resolve_left h2)
  have hsingle (j : Fin n) : j ∈ N ↔ j = i :=
    ⟨unique_negative N s hs t hst hd i hi j, by rintro rfl; exact hi⟩
  have hsq := fixed_iff_square i s (fun j => by simpa only [hsingle j] using hs j)
  have hr : c.range = (squareAt i).range := by
    ext p
    exact (hfix p).symm.trans (hsq p)
  exact ⟨(AlgEquiv.ofInjective c hc).trans ((Subalgebra.equivOfEq _ _ hr).trans
    (AlgEquiv.ofInjective _ (squareAt_injective i)).symm)⟩

theorem noetherian_hopf {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : R →+* R) (hs : Function.Surjective F) : Function.Injective F := by
  let G : ℕ → (R →+* R) := Nat.rec (RingHom.id R) (fun _ g => F.comp g)
  have hsur (k : ℕ) : Function.Surjective (G k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hs.comp ih
  let K := fun k => RingHom.ker (G k)
  obtain ⟨_, ⟨k, rfl⟩, hm⟩ := (inferInstance : WellFoundedGT (Ideal R)).has_min
    (Set.range K) ⟨K 0, 0, rfl⟩
  have hle : K k ≤ K (k+1) := by
    intro p hp
    change G k p = 0 at hp
    change F (G k p) = 0
    rw [hp, map_zero]
  have heq : K k = K (k+1) :=
    (lt_or_eq_of_le hle).resolve_left (hm _ ⟨k+1,rfl⟩)
  intro x y hxy
  obtain ⟨p,hp⟩ := hsur k (x-y)
  have hmem : p ∈ K (k+1) := by
    change F (G k p) = 0
    rw [hp, map_sub, hxy, sub_self]
  rw [← heq] at hmem
  change G k p = 0 at hmem
  exact sub_eq_zero.mp (hp.symm.trans hmem)

def earlier {n : ℕ} (i : Fin n) : Subalgebra ℂ (S n) :=
  Algebra.adjoin ℂ ((fun j : Fin n => (X j : S n)) '' {j | j < i})

theorem triangular_surjective {n : ℕ} (F : S n →ₐ[ℂ] S n)
    (h : ∀ i, F (X i) - X i ∈ earlier i) : Function.Surjective F := by
  have hx (i : Fin n) : X i ∈ F.range := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hs : earlier i ≤ F.range := by
        apply Algebra.adjoin_le
        rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      have hi := F.range.sub_mem (show F (X i) ∈ F.range from ⟨_, rfl⟩) (hs (h i))
      simpa only [sub_sub_cancel] using hi
  intro p
  change p ∈ F.range
  induction p using MvPolynomial.induction_on with
  | C c => exact F.range.algebraMap_mem c
  | add p q hp hq => exact F.range.add_mem hp hq
  | mul_X p i hp => exact F.range.mul_mem hp (hx i)

theorem triangular_eigenchart {n : ℕ} (s : S n →ₐ[ℂ] S n) (hss : ∀ p, s (s p) = p)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (X i) + X i else s (X i) - X i) ∈ earlier i) :
    ∃ E : S n ≃ₐ[ℂ] S n, ∀ i, s (E (X i)) = if i ∈ N then -E (X i) else E (X i) := by
  let u : S n := C ((2 : ℂ)⁻¹)
  have hu : (2 : S n) * u = 1 := two_mul_half
  have hsu : s u = u := s.commutes _
  let F : S n →ₐ[ℂ] S n := aeval fun i =>
    u * (if i ∈ N then X i - s (X i) else X i + s (X i))
  have FX (i : Fin n) : F (X i) =
      u * (if i ∈ N then X i - s (X i) else X i + s (X i)) := aeval_X _ _
  have hsur : Function.Surjective F := by
    apply triangular_surjective
    intro i
    have hum : u ∈ earlier i := (earlier i).algebraMap_mem _
    by_cases hi : i ∈ N
    · have hq : s (X i) + X i ∈ earlier i := by simpa only [if_pos hi] using htri i
      have he : F (X i) - X i = -(u * (s (X i) + X i)) := by
        rw [FX, if_pos hi]
        linear_combination X i * hu
      rw [he]
      exact (earlier i).neg_mem ((earlier i).mul_mem hum hq)
    · have hq : s (X i) - X i ∈ earlier i := by simpa only [if_neg hi] using htri i
      have he : F (X i) - X i = u * (s (X i) - X i) := by
        rw [FX, if_neg hi]
        linear_combination X i * hu
      rw [he]
      exact (earlier i).mul_mem hum hq
  refine ⟨AlgEquiv.ofBijective F ⟨noetherian_hopf F.toRingHom hsur, hsur⟩, ?_⟩
  intro i
  change s (F (X i)) = if i ∈ N then -F (X i) else F (X i)
  by_cases hi : i ∈ N
  · simp only [FX, if_pos hi, map_mul, map_sub, hsu, hss]
    ring
  · simp only [FX, if_neg hi, map_mul, map_add, hsu, hss]
    ring

theorem triangular_descent {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (hc : Function.Injective c)
    (t : S n) (ht : t ≠ 0)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (s : S n →ₐ[ℂ] S n) (hsc : ∀ a, s (c a) = c a) (hst : s t = -t)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (X i) + X i else s (X i) - X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  have hss (p : S n) : s (s p) = p := by
    obtain ⟨a,b,rfl⟩ := hn p
    simp only [map_add, map_mul, hsc, hst, map_neg, neg_neg]
  obtain ⟨E,hE⟩ := triangular_eigenchart s hss N htri
  let c' := E.symm.toAlgHom.comp c
  let s' := E.symm.toAlgHom.comp (s.comp E.toAlgHom)
  apply diagonal_descent c' (E.symm.injective.comp hc) (E.symm t) ?_ ?_ s' ?_ ?_ N ?_
  · intro hz
    exact ht (E.symm.injective (hz.trans (map_zero E.symm).symm))
  · intro p
    obtain ⟨a,b,h⟩ := hn (E p)
    refine ⟨a,b,?_⟩
    change p = E.symm (c a) + E.symm (c b) * E.symm t
    simpa only [map_add, map_mul, AlgEquiv.symm_apply_apply] using congrArg E.symm h
  · intro a
    change E.symm (s (E (E.symm (c a)))) = E.symm (c a)
    rw [E.apply_symm_apply, hsc]
  · change E.symm (s (E (E.symm t))) = -E.symm t
    rw [E.apply_symm_apply, hst, map_neg]
  · intro j
    change E.symm (s (E (X j))) = _
    by_cases hj : j ∈ N <;> simp [hE, hj]

def project {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) : Polynomial A →ₐ[ℂ] S n :=
  (qc_cc (S n)).comp E.toAlgHom

open Polynomial in
theorem cancellation_of_triangular_quadratic_multisection
    {n : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X)
    (s : S n →ₐ[ℂ] S n)
    (hsc : ∀ a : A, s (project E (Polynomial.C a)) = project E (Polynomial.C a))
    (hst : s (project E Polynomial.X) = -project E Polynomial.X)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (MvPolynomial.X i) + MvPolynomial.X i
      else s (MvPolynomial.X i) - MvPolynomial.X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  let H : Polynomial A := Polynomial.X ^ 2 + Polynomial.C d
  let k := project E
  let c : A →ₐ[ℂ] S n := k.comp Polynomial.CAlgHom
  let t : S n := k Polynomial.X
  have degH : H.natDegree = 2 := by
    have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (p := (Polynomial.X : Polynomial A) ^ 2) (q := Polynomial.C d) (by simp)
    simpa [H] using h
  have H0 : H ≠ 0 := by rintro h; simp [h] at degH
  have hker (p : Polynomial A) (hp : k p = 0) : H ∣ p := by
    have h := Polynomial.X_dvd_sub_C (p := E p)
    change (E p).coeff 0 = 0 at hp
    rw [hp, map_zero, sub_zero] at h
    obtain ⟨r, hr⟩ := h
    refine ⟨E.symm r, E.injective ?_⟩
    rw [map_mul, show E H = Polynomial.X from hH, E.apply_symm_apply, hr]
  have small (p : Polynomial A) (hp : k p = 0) (hl : p.natDegree < 2) : p = 0 := by
    by_contra hp0
    obtain ⟨r, hr⟩ := hker p hp
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hp0
    have h := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul H0 hr0, degH] at h
    omega
  have hc : Function.Injective c := by
    intro a b hab
    have hh : k (Polynomial.C (a-b)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    have hz := small _ hh (by simp)
    exact sub_eq_zero.mp (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
  have ht : t ≠ 0 := by
    intro hz
    exact Polynomial.X_ne_zero (small _ hz (by simp))
  have rel : t*t = -c d := by
    have hh : k H = 0 := by
      change qc_cc _ (E H) = 0
      rw [show E H = Polynomial.X from hH]
      exact Polynomial.coeff_X_zero
    change k (Polynomial.X ^ 2 + Polynomial.C d) = 0 at hh
    simp only [map_add, map_pow] at hh
    change k Polynomial.X * k Polynomial.X = - k (Polynomial.C d)
    linear_combination hh
  have normal (p : Polynomial A) : ∃ a b : A, k p = c a + c b * t := by
    have step (p : Polynomial A) (hp : ∃ a b : A, k p = c a + c b * t) :
        ∃ a b : A, k (p * Polynomial.X) = c a + c b * t := by
      obtain ⟨a,b,h⟩ := hp
      refine ⟨-(b*d),a,?_⟩
      rw [map_mul, h]
      change (c a + c b * t) * t = c (-(b*d)) + c a * t
      rw [add_mul, mul_assoc, rel, map_neg, map_mul, mul_neg, add_comm]
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,0,by simp [c]⟩
    | add p q hp hq =>
      obtain ⟨a,b,h⟩ := hp
      obtain ⟨a',b',h'⟩ := hq
      exact ⟨a+a', b+b', by rw [map_add, h, h', map_add, map_add]; ring⟩
    | monomial n a ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
  apply triangular_descent c hc t ht ?_ s hsc hst N htri
  intro p
  have hh : k (E.symm (Polynomial.C p)) = p := by
    change qc_cc _ (E (E.symm (Polynomial.C p))) = p
    rw [E.apply_symm_apply]
    exact Polynomial.coeff_C_zero
  rw [← hh]
  exact normal _

def reflectX {A : Type} [CommRing A] [Algebra ℂ A] : Polynomial A →ₐ[ℂ] Polynomial A :=
  Polynomial.eval₂AlgHom Polynomial.CAlgHom (-Polynomial.X) (fun _ => Commute.all _ _)

theorem reflectX_C {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    reflectX (Polynomial.C a) = Polynomial.C a := by
  simp [reflectX, Polynomial.eval₂AlgHom_apply]

theorem reflectX_X {A : Type} [CommRing A] [Algebra ℂ A] :
    reflectX (Polynomial.X : Polynomial A) = -Polynomial.X := by
  simp [reflectX, Polynomial.eval₂AlgHom_apply]

def deck {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) : S n →ₐ[ℂ] S n :=
  ((((project E).comp reflectX).comp E.symm.toAlgHom).comp Polynomial.CAlgHom)

theorem deck_project {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X) (p : Polynomial A) :
    deck E (project E p) = project E (reflectX p) := by
  let F := ((project E).comp reflectX).comp E.symm.toAlgHom
  have hflip : reflectX (Polynomial.X ^ 2 + Polynomial.C d) =
      Polynomial.X ^ 2 + Polynomial.C d := by
    rw [map_add, map_pow, reflectX_X, reflectX_C] <;> ring
  have hF : F Polynomial.X = 0 := by
    change project E (reflectX (E.symm Polynomial.X)) = 0
    rw [← hH, E.symm_apply_apply, hflip]
    change qc_cc _ (E (Polynomial.X ^ 2 + Polynomial.C d)) = 0
    rw [hH]
    exact Polynomial.coeff_X_zero
  change F (Polynomial.C (qc_cc _ (E p))) = project E (reflectX p)
  rw [qc_drop F hF]
  change project E (reflectX (E.symm (E p))) = project E (reflectX p)
  rw [E.symm_apply_apply]

theorem cancellation_from_multisection_chart
    {n : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then deck E (X i) + X i
      else deck E (X i) - X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  apply cancellation_of_triangular_quadratic_multisection E d hH (deck E) ?_ ?_ N htri
  · intro a
    rw [deck_project E d hH, reflectX_C]
  · rw [deck_project E d hH, reflectX_X, map_neg]

end
end Multisection



end Problem
