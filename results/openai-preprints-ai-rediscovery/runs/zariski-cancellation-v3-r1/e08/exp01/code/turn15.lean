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

namespace PlaneAxisDescent

noncomputable section

abbrev Tower (R : Type) [CommRing R] := Polynomial (Polynomial R)
abbrev Plane := MvPolynomial (Fin 2) ℂ

private def subst₂ {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : Tower R →ₐ[R] B :=
  Polynomial.eval₂AlgHom (Polynomial.aeval z) y (fun _ => Commute.all _ _)

private theorem subst_z {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : subst₂ (R := R) z y (Polynomial.C Polynomial.X) = z := by
  simp [subst₂, Polynomial.eval₂AlgHom_apply]

private theorem subst_y {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (z y : B) : subst₂ (R := R) z y Polynomial.X = y := by
  simp [subst₂, Polynomial.eval₂AlgHom_apply]

private theorem tower_id {R : Type} [CommRing R] (f : Tower R →ₐ[R] Tower R)
    (hz : f (Polynomial.C Polynomial.X) = Polynomial.C Polynomial.X)
    (hy : f Polynomial.X = Polynomial.X) : f = AlgHom.id R _ := by
  apply Polynomial.algHom_ext'
  · apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact f.commutes c
    · exact hz
  · exact hy

private theorem swap_exists (R : Type) [CommRing R] :
    ∃ σ : Tower R ≃ₐ[R] Tower R,
      σ Polynomial.X = Polynomial.C Polynomial.X ∧
      σ (Polynomial.C Polynomial.X) = Polynomial.X := by
  let f : Tower R →ₐ[R] Tower R := subst₂ Polynomial.X (Polynomial.C Polynomial.X)
  have hz : f (Polynomial.C Polynomial.X) = Polynomial.X := subst_z _ _
  have hy : f Polynomial.X = Polynomial.C Polynomial.X := subst_y _ _
  have h : f.comp f = AlgHom.id R _ :=
    tower_id _ ((congrArg f hz).trans hy) ((congrArg f hy).trans hz)
  exact ⟨AlgEquiv.ofAlgHom f f h h, hy, hz⟩

private theorem eval_CX (R : Type) [CommRing R] (p : Polynomial R) :
    Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) p = Polynomial.C p := by
  let f : Polynomial R →ₐ[R] Tower R := Polynomial.CAlgHom
  have h : Polynomial.aeval (Polynomial.C Polynomial.X : Tower R) = f := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      exact ((Polynomial.aeval (Polynomial.C Polynomial.X : Tower R)).commutes c).trans
        (f.commutes c).symm
    · exact Polynomial.aeval_X _
  exact DFunLike.congr_fun h p

section Approximation

variable {R B T : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing T] [Algebra R T]

private theorem evalDvd (r : Polynomial R) {a u v : B} (h : a ∣ u - v) :
    a ∣ Polynomial.aeval u r - Polynomial.aeval v r := by
  have step (p : Polynomial R)
      (hp : a ∣ Polynomial.aeval u p - Polynomial.aeval v p) :
      a ∣ Polynomial.aeval u (p * Polynomial.X) -
        Polynomial.aeval v (p * Polynomial.X) := by
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := h
    refine ⟨m * v + Polynomial.aeval u p * l, ?_⟩
    simp only [map_mul, Polynomial.aeval_X]
    linear_combination v * hm + (Polynomial.aeval u p) * hl
  induction r using Polynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨m + l, ?_⟩
    simp only [map_add]
    linear_combination hm + hl
  | monomial n c ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private def approx (r : Polynomial R) (a s : B) : ℕ → B
  | 0 => 0
  | n + 1 => s - a * Polynomial.aeval (approx r a s n) r

private theorem approxMap (r : Polynomial R) (f : B →ₐ[R] T) (a s : B) (d : ℕ) :
    f (approx r a s d) = approx r (f a) (f s) d := by
  induction d with
  | zero => simp [approx]
  | succ d ih =>
    change f (s - a * Polynomial.aeval (approx r a s d) r) =
      f s - f a * Polynomial.aeval (approx r (f a) (f s) d) r
    rw [map_sub, map_mul, ← Polynomial.aeval_algHom_apply f, ih]

private theorem approxStep (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ approx r a s (d + 1) - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨m, hm⟩ := evalDvd r ih
    refine ⟨-m, ?_⟩
    change (s - a * Polynomial.aeval (approx r a s (d + 1)) r) -
      (s - a * Polynomial.aeval (approx r a s d) r) = a ^ (d + 1) * (-m)
    rw [pow_succ]
    linear_combination -a * hm

private theorem approxResidual (r : Polynomial R) (a s : B) (d : ℕ) :
    a ^ d ∣ s - (approx r a s d + a * Polynomial.aeval (approx r a s d) r) := by
  obtain ⟨m, hm⟩ := approxStep r a s d
  refine ⟨m, ?_⟩
  change (s - a * Polynomial.aeval (approx r a s d) r) - approx r a s d = _ at hm
  linear_combination hm

private theorem approxLeft (r : Polynomial R) (a s t : B) (d : ℕ)
    (hs : a ^ d ∣ s - (t + a * Polynomial.aeval t r)) :
    a ^ d ∣ t - approx r a s d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : a ^ d ∣ a ^ (d + 1) := ⟨a, pow_succ a d⟩
    obtain ⟨m, hm⟩ := evalDvd r (ih (hpow.trans hs))
    obtain ⟨j, hj⟩ := hs
    refine ⟨-j - m, ?_⟩
    change t - (s - a * Polynomial.aeval (approx r a s d) r) = _
    rw [pow_succ] at hj ⊢
    linear_combination -hj - a * hm

end Approximation

theorem outer_axis_lift {R : Type} [CommRing R] [IsDomain R]
    (x : R) (hx : x ≠ 0) (d : ℕ) (p : Polynomial R)
    (hp : Polynomial.C x ∣ p - Polynomial.X) :
    ∃ J : Tower R ≃ₐ[R] Tower R, J Polynomial.X =
      Polynomial.C p + Polynomial.C (Polynomial.C x) ^ d * Polynomial.X := by
  obtain ⟨r, hr⟩ := hp
  have hp' : p = Polynomial.X + Polynomial.C x * r := by linear_combination hr
  let S := Tower R
  let a : S := Polynomial.C (Polynomial.C x)
  let z : S := Polynomial.C Polynomial.X
  let y : S := Polynomial.X
  let Pval : S → S := fun b => b + a * Polynomial.aeval b r
  let s := Pval z + a ^ d * y
  have hs : s - Pval z = a ^ d * y := by dsimp only [s]; ring
  obtain ⟨u, hu⟩ := approxLeft r a s z d ⟨y, hs⟩
  let t := approx r a y d + a ^ d * z
  have ht : t - approx r a y d = a ^ d * z := by dsimp only [t]; ring
  obtain ⟨m, hm⟩ := evalDvd r (show a ^ d ∣ t - approx r a y d from ⟨z, ht⟩)
  obtain ⟨k, hk⟩ := approxResidual r a y d
  let v := k - z - a * m
  have hv : y - Pval t = a ^ d * v := by
    dsimp only [Pval, v]
    linear_combination hk - ht - a * hm
  let F : S →ₐ[R] S := subst₂ u s
  let G : S →ₐ[R] S := subst₂ t v
  have fz : F z = u := subst_z _ _
  have fy : F y = s := subst_y _ _
  have gz : G z = t := subst_z _ _
  have gy : G y = v := subst_y _ _
  have fa : F a = a := F.commutes x
  have ga : G a = a := G.commutes x
  have pmap (E : S →ₐ[R] S) (b : S) : E (Pval b) = Pval (E b) := by
    have ea : E a = a := E.commutes x
    simp only [Pval, map_add, map_mul, ea, ← Polynomial.aeval_algHom_apply E]
  have ft : F t = z := by
    change F (approx r a y d + a ^ d * z) = z
    rw [map_add, map_mul, map_pow, approxMap, fa, fy, fz]
    linear_combination -hu
  have gs : G s = y := by
    change G (Pval z + a ^ d * y) = y
    rw [map_add, map_mul, map_pow, pmap, ga, gz, gy]
    linear_combination -hv
  have ha0 : a ≠ 0 := Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hx)
  have fv : F v = y := by
    have h := congrArg F hv
    rw [map_sub, fy, pmap, ft, map_mul, map_pow, fa] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans hs)
  have gu : G u = z := by
    have h := congrArg G hu
    rw [map_sub, gz, approxMap, ga, gs, map_mul, map_pow, ga] at h
    exact mul_left_cancel₀ (pow_ne_zero d ha0) (h.symm.trans ht)
  have hFG : F.comp G = AlgHom.id R S :=
    tower_id _ ((congrArg F gz).trans ft) ((congrArg F gy).trans fv)
  have hGF : G.comp F = AlgHom.id R S :=
    tower_id _ ((congrArg G fz).trans gu) ((congrArg G fy).trans gs)
  have he : Polynomial.aeval z p = Pval z := by
    change Polynomial.aeval z p = z + (algebraMap R S) x * Polynomial.aeval z r
    rw [hp', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF,
    fy.trans (congrArg (· + a ^ d * y) (he.symm.trans (eval_CX R p)))⟩

private theorem mapC {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) (b : B) :
    Polynomial.mapAlgEquiv L (Polynomial.C b) = Polynomial.C (L b) :=
  Polynomial.map_C _

private theorem mapX {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) :
    Polynomial.mapAlgEquiv L Polynomial.X = Polynomial.X :=
  Polynomial.map_X _

private theorem mapShape {B D : Type} [CommRing B] [CommRing D]
    [Algebra ℂ B] [Algebra ℂ D] (L : B ≃ₐ[ℂ] D) (f x : B) (d : ℕ) :
    Polynomial.mapAlgEquiv L (Polynomial.C f + Polynomial.C x ^ d * Polynomial.X) =
      Polynomial.C (L f) + Polynomial.C (L x) ^ d * Polynomial.X := by
  rw [map_add, map_mul, map_pow, mapC L f, mapC L x, mapX L]

private theorem descendTransport {A B D : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B) (L : B ≃ₐ[ℂ] D) (f x : B) (d : ℕ)
    (hs : e Polynomial.X = Polynomial.C f + Polynomial.C x ^ d * Polynomial.X)
    (J : Polynomial D ≃ₐ[ℂ] Polynomial D)
    (hJ : J Polynomial.X = Polynomial.C (L f) + Polynomial.C (L x) ^ d * Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] D) := by
  let M := Polynomial.mapAlgEquiv L
  have h : M (e Polynomial.X) = J Polynomial.X :=
    (congrArg M hs).trans ((mapShape L f x d).trans hJ.symm)
  exact qc_descend ((e.trans M).trans J.symm)
    ((congrArg J.symm h).trans (J.symm_apply_apply Polynomial.X))

private theorem descendAxis {A B R : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] [IsDomain R]
    (e : Polynomial A ≃ₐ[ℂ] Tower B) (d : ℕ) (F : Polynomial B)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (x : R) (hx : x ≠ 0) (L : Polynomial B ≃ₐ[ℂ] Polynomial R)
    (hLx : L Polynomial.X = Polynomial.C x)
    (hLg : L (Polynomial.C (F.coeff 0)) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] Polynomial R) := by
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := F)
  have hmod : Polynomial.C x ∣ L F - Polynomial.X := by
    refine ⟨L r, ?_⟩
    simpa only [map_sub, map_mul, hLx, hLg] using congrArg L hr
  obtain ⟨J, hJ⟩ := outer_axis_lift x hx d (L F) hmod
  apply descendTransport e L F Polynomial.X d hs (J.restrictScalars ℂ)
  change J Polynomial.X = _
  rw [hLx]
  exact hJ

private theorem moveAxis {B V : Type} [CommRing B] [Algebra ℂ B]
    [CommRing V] [Algebra ℂ V] (E : B ≃ₐ[ℂ] Polynomial V) (g : B)
    (hg : E g = Polynomial.X) :
    ∃ L : Polynomial B ≃ₐ[ℂ] Tower V,
      L Polynomial.X = Polynomial.C Polynomial.X ∧ L (Polynomial.C g) = Polynomial.X := by
  obtain ⟨σ, hy, hz⟩ := swap_exists V
  have h : Polynomial.mapAlgEquiv E (Polynomial.C g) = Polynomial.C Polynomial.X :=
    (mapC E g).trans (congrArg Polynomial.C hg)
  exact ⟨(Polynomial.mapAlgEquiv E).trans (σ.restrictScalars ℂ),
    (congrArg σ (mapX E)).trans hy, (congrArg σ h).trans hz⟩

theorem cancellation_of_residual_axis {A B V : Type}
    [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing V] [Algebra ℂ V] [IsDomain V]
    (e : Polynomial A ≃ₐ[ℂ] Tower B) (d : ℕ) (F : Polynomial B)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (E : B ≃ₐ[ℂ] Polynomial V) (hg : E (F.coeff 0) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] Tower V) := by
  obtain ⟨L, hx, hz⟩ := moveAxis E (F.coeff 0) hg
  exact descendAxis e d F hs (Polynomial.X : Polynomial V) Polynomial.X_ne_zero L hx hz

private def standard3 : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] Tower (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 2).trans (Polynomial.mapAlgEquiv
    ((MvPolynomial.finSuccEquiv ℂ 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))))

theorem cancellation_of_plane_coordinate
    {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (F : Polynomial Plane)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X)
    (E : Plane ≃ₐ[ℂ] Tower ℂ) (hg : E (F.coeff 0) = Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  obtain ⟨b⟩ := cancellation_of_residual_axis e d F hs E hg
  exact ⟨b.trans standard3.symm⟩

def HasLineFiber (g : Plane) : Prop :=
  ∃ (c : ℂ) (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ ∧
    ∀ f, φ f = 0 ↔ g - MvPolynomial.C c ∣ f

def RegularFiberInput : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (F : Polynomial Plane),
    d ≠ 0 →
    e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X →
    HasLineFiber (F.coeff 0)

def EmbeddedLineStraightening : Prop :=
  ∀ (φ : Plane →ₐ[ℂ] Polynomial ℂ), Function.Surjective φ →
    ∃ E : Plane ≃ₐ[ℂ] Tower ℂ, ∀ f, φ f = 0 ↔ Polynomial.X ∣ E f

private theorem affineCoordinate {R : Type} [CommRing R] [IsDomain R]
    (p : Polynomial R) (c : R)
    (h₁ : Polynomial.X ∣ p - Polynomial.C c)
    (h₂ : p - Polynomial.C c ∣ Polynomial.X) :
    ∃ D : Polynomial R ≃ₐ[R] Polynomial R, D Polynomial.X = p := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (Polynomial.X : Polynomial R) ≠ 0)
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  have hu0 : u ≠ 0 := by rintro rfl; simp at huv
  have hv0 : v ≠ 0 := by rintro rfl; simp at huv
  have hd := congrArg Polynomial.natDegree huv
  rw [Polynomial.natDegree_mul hu0 hv0, Polynomial.natDegree_one] at hd
  have hconst (w : Polynomial R) (hw : w.natDegree = 0) :
      Polynomial.C (w.coeff 0) = w := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      have hz : w.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  let a := u.coeff 0
  let b := v.coeff 0
  have hua : Polynomial.C a = u := hconst u (by omega)
  have hvb : Polynomial.C b = v := hconst v (by omega)
  have hab : Polynomial.C a * Polynomial.C b = (1 : Polynomial R) := by
    rw [hua, hvb, huv]
  have hp : p = Polynomial.C c + Polynomial.X * Polynomial.C a := by
    rw [hua]
    linear_combination hu
  let t : Polynomial R := (Polynomial.X - Polynomial.C c) * Polynomial.C b
  let F : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval p
  let G : Polynomial R →ₐ[R] Polynomial R := Polynomial.aeval t
  have fx : F Polynomial.X = p := Polynomial.aeval_X _
  have gx : G Polynomial.X = t := Polynomial.aeval_X _
  have fc (r : R) : F (Polynomial.C r) = Polynomial.C r := F.commutes r
  have gc (r : R) : G (Polynomial.C r) = Polynomial.C r := G.commutes r
  have ft : F t = Polynomial.X := by
    simp only [t, map_mul, map_sub, fx, fc]
    rw [hp]
    linear_combination Polynomial.X * hab
  have gp : G p = Polynomial.X := by
    rw [hp]
    simp only [map_add, map_mul, gx, gc, t]
    linear_combination (Polynomial.X - Polynomial.C c) * hab
  have onX (J K : Polynomial R →ₐ[R] Polynomial R)
      (h : J (K Polynomial.X) = Polynomial.X) :
      J.comp K = AlgHom.id R (Polynomial R) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      change J (K (Polynomial.C r)) = Polynomial.C r
      exact (congrArg J (K.commutes r)).trans (J.commutes r)
    · exact h
  exact ⟨AlgEquiv.ofAlgHom F G (onX F G (by rw [gx, ft]))
    (onX G F (by rw [fx, gp])), fx⟩

theorem coordinate_of_line_fiber (g : Plane) (hf : HasLineFiber g)
    (hAMS : EmbeddedLineStraightening) :
    ∃ E : Plane ≃ₐ[ℂ] Tower ℂ, E g = Polynomial.X := by
  obtain ⟨c, φ, hs, hker⟩ := hf
  obtain ⟨E, hE⟩ := hAMS φ hs
  let b : Polynomial ℂ := Polynomial.C c
  have hc : E (MvPolynomial.C c) = Polynomial.C b := E.commutes c
  have he : E (g - MvPolynomial.C c) = E g - Polynomial.C b := by rw [map_sub, hc]
  have h₁ : Polynomial.X ∣ E g - Polynomial.C b := by
    rw [← he]
    exact (hE _).mp ((hker _).mpr (dvd_refl _))
  have h₂ : E g - Polynomial.C b ∣ Polynomial.X := by
    have hz : φ (E.symm Polynomial.X) = 0 := (hE _).mpr (by simp)
    obtain ⟨u, hu⟩ := (hker _).mp hz
    refine ⟨E u, ?_⟩
    simpa only [E.apply_symm_apply, map_mul, he] using congrArg E hu
  obtain ⟨D, hD⟩ := affineCoordinate (E g) b h₁ h₂
  refine ⟨E.trans (D.symm.restrictScalars ℂ), ?_⟩
  change D.symm (E g) = Polynomial.X
  rw [← hD, D.symm_apply_apply]

theorem cancellation_of_geometric_inputs
    (hreg : RegularFiberInput) (hAMS : EmbeddedLineStraightening)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] Tower Plane) (d : ℕ) (hd : d ≠ 0) (F : Polynomial Plane)
    (hs : e Polynomial.X = Polynomial.C F + Polynomial.C Polynomial.X ^ d * Polynomial.X) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ) := by
  obtain ⟨E, hg⟩ := coordinate_of_line_fiber _ (hreg e d F hd hs) hAMS
  exact cancellation_of_plane_coordinate e d F hs E hg

end
end PlaneAxisDescent



end Problem
