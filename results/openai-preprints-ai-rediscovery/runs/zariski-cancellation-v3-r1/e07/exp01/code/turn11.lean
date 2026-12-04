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

namespace SixLND

variable {B Q : Type} [CommRing B] [Algebra ℂ B] [CommRing Q] [Algebra ℂ Q]

def jet (D : Derivation ℂ B B) (k : ℕ) : B →ₗ[ℂ] B := D.toLinearMap ^ k

theorem jet_step (D : Derivation ℂ B B) (k : ℕ) (p : B) :
    jet D (k+1) p = jet D k (D p) := by
  unfold jet
  rw [pow_succ]
  rfl

theorem jet_pad (D : Derivation ℂ B B) {k : ℕ} {p : B}
    (h : jet D k p = 0) (m : ℕ) : jet D (m+k) p = 0 := by
  change (D.toLinearMap ^ (m+k)) p = 0
  rw [pow_add]
  change jet D m (jet D k p) = 0
  rw [h, map_zero]

theorem jet_mul_zero (D : Derivation ℂ B B) (m n : ℕ) (p q : B)
    (hp : jet D m p = 0) (hq : jet D n q = 0) :
    jet D (m+n) (p*q) = 0 := by
  induction m generalizing n p q with
  | zero =>
    change p = 0 at hp
    simp [hp]
  | succ m ih =>
    induction n generalizing p q with
    | zero =>
      change q = 0 at hq
      simp [hq]
    | succ n jh =>
      have hp' : jet D m (D p) = 0 := (jet_step D m p).symm.trans hp
      have hq' : jet D n (D q) = 0 := (jet_step D n q).symm.trans hq
      have e₁ := ih (n+1) (D p) q hp' hq
      have e₂ := jh p (D q) hp hq'
      rw [show (m+1)+(n+1) = ((m+1)+n)+1 by omega, jet_step,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, e₂,
        mul_comm q (D p), show (m+1)+n = m+(n+1) by omega, e₁, add_zero]

def dies (D : Derivation ℂ B B) (p : B) : Prop := ∃ k, jet D k p = 0

def nilAlg (D : Derivation ℂ B B) : Subalgebra ℂ B where
  carrier := {p | dies D p}
  add_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨m+k, ?_⟩
    rw [map_add, jet_pad D hk m, Nat.add_comm m k, jet_pad D hm k, add_zero]
  mul_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k+m, jet_mul_zero D k m p q hk hm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨1, ?_⟩
    change (D.toLinearMap ^ 1) _ = 0
    rw [pow_one]
    exact D.map_algebraMap c

theorem nil_pre (D : Derivation ℂ B B) {p : B} (hp : D p ∈ nilAlg D) :
    p ∈ nilAlg D := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k+1, (jet_step D k p).trans hk⟩

theorem nil_fixed (D : Derivation ℂ B B) {p : B} (hp : D p = 0) :
    p ∈ nilAlg D := nil_pre D (hp ▸ (nilAlg D).zero_mem)

theorem nil_transfer (D d : Derivation ℂ B B) (k : B) (hk : D k = 0)
    (free : B → Prop) (hs : ∀ p, free p → free (d p))
    (hl : ∀ p, free p → D p = k * d p) (p : B) (hp : free p) (hn : dies d p) :
    p ∈ nilAlg D := by
  obtain ⟨m, hm⟩ := hn
  induction m generalizing p with
  | zero =>
    change p = 0 at hm
    simp [hm]
  | succ m ih =>
    apply nil_pre
    rw [hl p hp]
    exact (nilAlg D).mul_mem (nil_fixed D hk)
      (ih (d p) (hs p hp) ((jet_step d m p).symm.trans hm))

open MvPolynomial

theorem nil_all {ι : Type} (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (hX : ∀ i, X i ∈ nilAlg D) (p : MvPolynomial ι ℂ) : dies D p := by
  change p ∈ nilAlg D
  induction p using MvPolynomial.induction_on with
  | C c => exact (nilAlg D).algebraMap_mem c
  | add p q hp hq => exact (nilAlg D).add_mem hp hq
  | mul_X p i hp => exact (nilAlg D).mul_mem hp (hX i)

theorem descend (π : B →ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (D : Derivation ℂ B B) (hker : ∀ p, π p = 0 → π (D p) = 0)
    (hnil : ∀ p, dies D p) :
    ∃ E : Derivation ℂ Q Q, (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  classical
  let f := fun q => π (D ((hπ q).choose))
  have hf (p : B) : f (π p) = π (D p) := by
    have H := hker ((hπ (π p)).choose - p) (by rw [map_sub, (hπ (π p)).choose_spec, sub_self])
    simpa [f, map_sub, sub_eq_zero] using H
  let L : Q →ₗ[ℂ] Q :=
    { toFun := f
      map_add' := by
        intro q r
        obtain ⟨p, rfl⟩ := hπ q
        obtain ⟨s, rfl⟩ := hπ r
        rw [← map_add, hf, map_add, map_add, hf, hf]
      map_smul' := by
        intro c q
        obtain ⟨p, rfl⟩ := hπ q
        rw [← map_smul, hf, D.map_smul, map_smul, hf]
        rfl }
  let E : Derivation ℂ Q Q := Derivation.mk' L (by
    intro q r
    obtain ⟨p, rfl⟩ := hπ q
    obtain ⟨s, rfl⟩ := hπ r
    change f (π p * π s) = π p • f (π s) + π s • f (π p)
    rw [← map_mul, hf, Derivation.leibniz, hf, hf, map_add]
    simp [smul_eq_mul])
  refine ⟨E, hf, ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := hπ q
  have he (k : ℕ) (v : B) : jet E k (π v) = π (jet D k v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [jet_step, jet_step, show E (π v) = π (D v) from hf v, ih]
  obtain ⟨k, hk⟩ := hnil p
  exact ⟨k, by rw [he, hk, map_zero]⟩

theorem descend_principal (F : B) (D : Derivation ℂ B B)
    (hF : D F = 0) (hnil : ∀ p, dies D p) :
    let I : Ideal B := Ideal.span {F}
    let π := Ideal.Quotient.mkₐ ℂ I
    ∃ E : Derivation ℂ (B ⧸ I) (B ⧸ I),
      (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  let I : Ideal B := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  apply descend π Ideal.Quotient.mk_surjective D _ hnil
  intro p hp
  have hm : p ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hz : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  simp [Derivation.leibniz, smul_eq_mul, hF, hz]

end SixLND

namespace SixFields
open MvPolynomial SixLND
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4
abbrev I : Ideal S := Ideal.span {F}
abbrev A := S ⧸ I
abbrev π : S →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I

inductive Move
  | dt | dv | dh | lower | upper | cross

def axis : Move → Fin 7
  | .cross => 6
  | _ => 5

def den : Move → S
  | .cross => b
  | _ => a

def speed : Move → Fin 7 → S
  | .dt    => ![0, 0, 0, 0, 1, 0, 0]
  | .dv    => ![0, 0, 0, 0, 0, 0, 1]
  | .dh    => ![0, 0, 0, 1, 0, 0, 0]
  | .lower => ![0, v 0, v 1 + v 1, 0, 0, 0, 0]
  | .upper => ![v 1 + v 1, v 2, 0, 0, 0, 0, 0]
  | .cross => ![v 2 + v 2, v 3, 0, 0, 0, 0, 0]

def raw (m : Move) : Derivation ℂ S S := mkDerivation ℂ (speed m)

theorem raw_X (m : Move) (j : Fin 7) : raw m (X j) = speed m j :=
  mkDerivation_X _ _ _

theorem raw_den (m : Move) : raw m (den m) = 0 := by
  cases m <;>
    simp [den, a, b, v, Derivation.leibniz, smul_eq_mul, raw_X, speed] <;> ring

theorem partial_den (m : Move) : pderiv (axis m) (den m) = 0 := by
  cases m <;>
    norm_num [axis, den, a, b, v, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

theorem partial_F (m : Move) : pderiv (axis m) F = den m := by
  cases m <;>
    norm_num [axis, den, F, a, b, r, v, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_apply]

theorem speed_free (m : Move) (j : Fin 7) : pderiv (axis m) (speed m j) = 0 := by
  cases m <;> fin_cases j <;> norm_num [axis, speed, v, pderiv_X, Pi.single_apply]

theorem raw_axis (m : Move) : raw m (X (axis m)) = 0 := by
  rw [raw_X]
  cases m <;> rfl

theorem partial_raw (m : Move) (p : S) :
    pderiv (axis m) (raw m p) = raw m (pderiv (axis m) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc (D : Derivation ℂ S S) : D (C c) = 0 := D.map_algebraMap c
    simp only [hc, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : pderiv (axis m) (raw m (X j)) = raw m (pderiv (axis m) (X j)) := by
      rw [raw_X, speed_free, pderiv_X]
      by_cases he : j = axis m <;> simp [he]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hj]
    ring

def lift (m : Move) : Derivation ℂ S S :=
  den m • raw m - raw m F • pderiv (axis m)

theorem lift_apply (m : Move) (p : S) :
    lift m p = den m * raw m p - raw m F * pderiv (axis m) p := rfl

theorem lift_F (m : Move) : lift m F = 0 := by
  rw [lift_apply, partial_F]
  ring

theorem lift_den (m : Move) : lift m (den m) = 0 := by
  simp [lift_apply, raw_den, partial_den]

theorem lift_axis (m : Move) : lift m (X (axis m)) = -raw m F := by
  simp [lift_apply, raw_axis, pderiv_X]

theorem axis_speed_free (m : Move) : pderiv (axis m) (raw m F) = 0 := by
  rw [partial_raw, partial_F, raw_den]

theorem raw_nil (m : Move) (p : S) : dies (raw m) p := by
  apply nil_all
  intro i
  refine ⟨3, ?_⟩
  change raw m (raw m (raw m (X i))) = 0
  cases m <;> fin_cases i <;> simp [raw_X, speed, v]

theorem free_nil (m : Move) (p : S) (hp : pderiv (axis m) p = 0) :
    p ∈ nilAlg (lift m) := by
  apply nil_transfer (lift m) (raw m) (den m) (lift_den m)
    (fun q => pderiv (axis m) q = 0) _ _ p hp (raw_nil m p)
  · intro q hq
    simp [partial_raw, hq]
  · intro q hq
    simp [lift_apply, hq]

theorem lift_nil (m : Move) (p : S) : dies (lift m) p := by
  apply nil_all
  intro i
  by_cases hi : i = axis m
  · subst i
    apply nil_pre
    rw [lift_axis]
    exact (nilAlg (lift m)).neg_mem (free_nil m _ (axis_speed_free m))
  · apply free_nil
    simp [pderiv_X, hi]

theorem six_lnds :
    ∃ E : Move → Derivation ℂ A A,
      (∀ m p, E m (π p) = π (lift m p)) ∧ ∀ m q, dies (E m) q := by
  choose E hE hn using fun m => descend_principal F (lift m) (lift_F m) (lift_nil m)
  exact ⟨E, hE, hn⟩

def t₀ : S := a * v 4 + b * v 5
def enc : Fin 7 → S :=
  ![v 0, v 1, v 2, v 3, t₀, (1+r*t₀)*v 4 + b*v 6, (1+r*t₀)*v 5 - a*v 6]
def chart : S →ₐ[ℂ] S := aeval enc
theorem chart_X (j : Fin 7) : chart (v j) = enc j := aeval_X _ _
theorem chart_a : chart a = a := by simp [a, chart_X, enc]
theorem chart_b : chart b = b := by simp [b, chart_X, enc]
theorem chart_r : chart r = r := by simp [r, chart_X, enc]
theorem chart_F : chart F = 0 := by
  simp [F, chart_a, chart_b, chart_r, chart_X, enc, t₀]
  ring

theorem chart_zero {p : S} (hp : π p = 0) : chart p = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  rw [map_mul, chart_F, zero_mul]

def α : S := -(v 2 * v 2 * v 4 * v 4)
def β : S := v 0 * v 4 * v 4
def u₁ : S := (1-r*v 4)*v 5 + α*v 4
def v₁ : S := (1-r*v 4)*v 6 + β*v 4
def w₁ : S := β*v 5 - α*v 6
def dec : Fin 7 → S := ![v 0, v 1, v 2, v 3, u₁, v₁, w₁]
def back : S →ₐ[ℂ] A := aeval (fun j => π (dec j))
theorem back_X (j : Fin 7) : back (v j) = π (dec j) := aeval_X _ _
theorem back_a : back a = π a := by simp [a, back_X, dec]
theorem back_b : back b = π b := by simp [b, back_X, dec]
theorem back_r : back r = π r := by simp [r, back_X, dec]

theorem decoder_id {R : Type*} [CommRing R] (a b r T U V α β : R)
    (hF : a*U + b*V = (1+r*T)*T) (hs : a*α + b*β = (r*T)^2) :
    let u := (1-r*T)*U + α*T
    let v := (1-r*T)*V + β*T
    let w := β*U - α*V
    a*u+b*v = T ∧ (1+r*T)*u+b*w = U ∧ (1+r*T)*v-a*w = V := by
  dsimp only
  constructor
  · linear_combination (1-r*T)*hF + T*hs
  constructor
  · linear_combination U*hs - α*hF
  · linear_combination V*hs - β*hF

set_option maxHeartbeats 1200000 in
theorem dec_eqs :
    π a * π u₁ + π b * π v₁ = π (v 4) ∧
    (1+π r*π (v 4))*π u₁ + π b*π w₁ = π (v 5) ∧
    (1+π r*π (v 4))*π v₁ - π a*π w₁ = π (v 6) := by
  have hf : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hf' : π a * π (v 5) + π b * π (v 6) = (1+π r*π (v 4))*π (v 4) := by
    simp only [F, map_sub, map_add, map_mul] at hf
    linear_combination hf
  have hs : a*α + b*β = (r*v 4)^2 := by unfold a b r α β; ring
  have hs' := congrArg π hs
  simp only [map_add, map_mul, map_pow] at hs'
  simpa only [u₁, v₁, w₁, map_sub, map_one, map_mul, map_add] using
    decoder_id _ _ _ _ _ _ _ _ hf' hs'

theorem back_t : back t₀ = π (v 4) := by
  rw [t₀, map_add, map_mul, map_mul, back_a, back_b, back_X, back_X]
  exact dec_eqs.1

set_option maxHeartbeats 1000000 in
theorem back_chart : back.comp chart = π := by
  apply MvPolynomial.algHom_ext
  intro j
  change back (chart (v j)) = π (v j)
  rw [chart_X]
  fin_cases j
  · exact back_X 0
  · exact back_X 1
  · exact back_X 2
  · exact back_X 3
  · exact back_t
  · change back ((1+r*t₀)*v 4 + b*v 6) = _
    simp only [map_add, map_one, map_mul, back_r, back_t, back_b, back_X]
    exact dec_eqs.2.1
  · change back ((1+r*t₀)*v 5 - a*v 6) = _
    simp only [map_sub, map_add, map_one, map_mul, back_r, back_t, back_a, back_X]
    exact dec_eqs.2.2

theorem chart_reflects_constants (p : S) (c : ℂ) (h : chart p = C c) :
    π p = algebraMap ℂ A c := by
  calc
    π p = (back.comp chart) p := by rw [back_chart]
    _ = back (C c) := congrArg back h
    _ = algebraMap ℂ A c := back.commutes c

def denCoeff {R : Type*} (a b : R) : Move → R
  | .cross => b
  | _ => a

def dir {R : Type*} [CommRing R] (x y z h : R) : Move → (Fin 7 → R) → R
  | .dt, g => g 4
  | .dv, g => g 6
  | .dh, g => g 3
  | .lower, g => x * g 1 + 2*y * g 2
  | .upper, g => 2*y * g 0 + z * g 1
  | .cross, g => 2*z * g 0 + h * g 1

theorem rank_three {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (x y z h dx dy dz : K) (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0)
    (e₁ : x*dy + 2*y*dz = 0)
    (e₂ : 2*y*dx + z*dy = 0)
    (e₃ : 2*z*dx + h*dy = 0) :
    dx = 0 ∧ dy = 0 ∧ dz = 0 := by
  have E : (z^2 - y*h)*dy = 0 := by linear_combination z*e₂ - y*e₃
  have Y := (mul_eq_zero.mp E).resolve_left hm
  have X : (2*y)*dx = 0 := by simpa [Y] using e₂
  have Z : (2*y)*dz = 0 := by simpa [Y] using e₁
  exact ⟨(mul_eq_zero.mp X).resolve_left (mul_ne_zero (by norm_num) hy), Y,
    (mul_eq_zero.mp Z).resolve_left (mul_ne_zero (by norm_num) hy)⟩

theorem point_minor :
    Matrix.det (!![(0:ℂ),2,2; 2,1,0; 2,0,0] : Matrix (Fin 3) (Fin 3) ℂ) = -4 := by
  norm_num [Matrix.det_fin_three]

theorem conormal {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x y z h a b : R) (g f : Fin 7 → R)
    (hf₅ : f 5 = a) (hf₆ : f 6 = b)
    (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0) (hb : b ≠ 0)
    (H : ∀ m, denCoeff a b m * dir x y z h m g -
      dir x y z h m f * g (axis m) = 0) :
    ∀ j, a*g j = f j*g 5 := by
  let w := fun j => a*g j - f j*g 5
  have h₄ : w 4 = 0 := H .dt
  have h₆ : w 6 = 0 := H .dv
  have h₃ : w 3 = 0 := H .dh
  have h₅ : w 5 = 0 := by simp [w, hf₅]
  have hL := H .lower
  have hU := H .upper
  have hC := H .cross
  dsimp only [denCoeff, dir, axis] at hL hU hC
  have eL : x*w 1 + 2*y*w 2 = 0 := by
    dsimp only [w]
    linear_combination hL
  have eU : 2*y*w 0 + z*w 1 = 0 := by
    dsimp only [w]
    linear_combination hU
  have hV : a*g 6 - b*g 5 = 0 := by simpa only [w, hf₆] using h₆
  have eC : b * (2*z*w 0 + h*w 1) = 0 := by
    dsimp only [w]
    linear_combination a*hC + (2*z*f 0 + h*f 1)*hV
  obtain ⟨h₀, h₁, h₂⟩ := rank_three x y z h _ _ _ hy hm eL eU
    ((mul_eq_zero.mp eC).resolve_left hb)
  intro j
  apply sub_eq_zero.mp
  change w j = 0
  fin_cases j <;> assumption

set_option maxHeartbeats 800000 in
theorem map_raw (φ : S →ₐ[ℂ] S) (m : Move) (p : S) :
    φ (raw m p) = dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m
      (fun i => φ (pderiv i p)) := by
  have H := qc_chain (AlgHom.id ℂ S) (raw m)
    (fun c => (raw m).map_algebraMap c) (fun u w => (raw m).map_add u w)
    (by intro u w; simp only [AlgHom.id_apply, Derivation.leibniz, smul_eq_mul]; ring) p
  rw [H, map_sum]
  simp only [raw_X, AlgHom.id_apply, map_mul]
  cases m <;> simp [Fin.sum_univ_succ, dir, speed, two_mul]

theorem constant_of_partials {ι : Type} (p : MvPolynomial ι ℂ)
    (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (Finsupp.ext h)
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have he : p.coeff d * ((m i : ℂ) + 1) = 0 := calc
    _ = (0 : MvPolynomial ι ℂ).coeff m := by
      simpa only [coeff_pderiv, hm] using
        congrArg (fun q : MvPolynomial ι ℂ => q.coeff m) (hp i)
    _ = 0 := rfl
  have hn : (m i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m i + 1 ≠ 0 by omega)
  have hz := (mul_eq_zero.mp he).resolve_right hn
  simp [hz, coeff_C, Ne.symm hd]

theorem pull_constant (φ : S →ₐ[ℂ] S) (F p a : S) (k : Fin 7)
    (hF : φ F = 0) (ha : a ≠ 0)
    (H : ∀ j, a * φ (pderiv j p) = φ (pderiv j F) * φ (pderiv k p)) :
    φ p = C ((φ p).coeff 0) := by
  apply constant_of_partials
  intro j
  have chain (q : S) : pderiv j (φ q) =
      ∑ i, pderiv j (φ (X i)) * φ (pderiv i q) :=
    qc_chain φ (fun w => pderiv j (φ w))
      (by intro c; rw [show φ (C c) = C c from φ.commutes c, pderiv_C])
      (by intro u w; simp)
      (by intro u w; simp only [map_mul, Derivation.leibniz, smul_eq_mul]; ring) q
  apply (mul_eq_zero.mp ?_).resolve_left ha
  calc
    a * pderiv j (φ p) =
        ∑ i, pderiv j (φ (X i)) * (a * φ (pderiv i p)) := by
      rw [chain p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, pderiv j (φ (X i)) * (φ (pderiv i F) * φ (pderiv k p)) := by
      simp only [H]
    _ = pderiv j (φ F) * φ (pderiv k p) := by
      rw [chain F, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hF, map_zero, zero_mul]

theorem open_nonzero :
    a ≠ 0 ∧ b ≠ 0 ∧ v 1 ≠ 0 ∧ (v 2)^2 - v 1 * v 3 ≠ 0 := by
  let pt : Fin 7 → ℂ := ![2,1,1,0,0,0,0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;>
    have hh := congrArg (eval pt) he <;> norm_num [a, b, v, pt] at hh

set_option maxHeartbeats 1000000 in
theorem kernel_lifts (p : S) (hp : ∀ m, π (lift m p) = 0) :
    ∃ c : ℂ, π p = algebraMap ℂ A c := by
  obtain ⟨ha, hb, hy, hm⟩ := open_nonzero
  have hd (m : Move) : chart (den m) = denCoeff a b m := by
    cases m <;> first | exact chart_a | exact chart_b
  have hx : chart (v 0) = v 0 := chart_X 0
  have hy' : chart (v 1) = v 1 := chart_X 1
  have hz : chart (v 2) = v 2 := chart_X 2
  have hh : chart (v 3) = v 3 := chart_X 3
  have f₅ : chart (pderiv 5 F) = a :=
    (congrArg chart (partial_F .dt)).trans chart_a
  have f₆ : chart (pderiv 6 F) = b :=
    (congrArg chart (partial_F .cross)).trans chart_b
  have H := conormal (v 0) (v 1) (v 2) (v 3) a b
    (fun j => chart (pderiv j p)) (fun j => chart (pderiv j F)) f₅ f₆ hy hm hb
    (fun m => by
      have h := chart_zero (hp m)
      simpa only [lift_apply, map_sub, map_mul, hd, map_raw, hx, hy', hz, hh] using h)
  exact ⟨(chart p).coeff 0, chart_reflects_constants p _
    (pull_constant chart F p a 5 chart_F ha H)⟩

theorem six_lnds_scalar_kernel :
    ∃ E : Move → Derivation ℂ A A,
      (∀ m p, E m (π p) = π (lift m p)) ∧ (∀ m q, dies (E m) q) ∧
      ∀ q : A, (∀ m, E m q = 0) ↔ ∃ c : ℂ, q = algebraMap ℂ A c := by
  obtain ⟨E, hE, hn⟩ := six_lnds
  refine ⟨E, hE, hn, ?_⟩
  intro q
  constructor
  · obtain ⟨p, rfl⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) q
    intro h
    exact kernel_lifts p (fun m => (hE m p).symm.trans (h m))
  · rintro ⟨c, rfl⟩ m
    exact (E m).map_algebraMap c

theorem makar_limanov_sixfold (q : A) :
    (∀ D : Derivation ℂ A A, (∀ p, dies D p) → D q = 0) ↔
      ∃ c : ℂ, q = algebraMap ℂ A c := by
  obtain ⟨E, _, hn, hE⟩ := six_lnds_scalar_kernel
  constructor
  · exact fun h => (hE q).mp (fun m => h (E m) (hn m))
  · rintro ⟨c, rfl⟩ D _
    exact D.map_algebraMap c

end
end SixFields



end Problem
