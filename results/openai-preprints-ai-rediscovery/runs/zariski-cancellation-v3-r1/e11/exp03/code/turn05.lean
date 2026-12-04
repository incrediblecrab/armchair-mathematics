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

namespace TorusDescent
open MvPolynomial
open scoped BigOperators

theorem finite_field_of_finiteType_int (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  have hf : (algebraMap ℤ K).Finite := by
    apply RingHom.finite_of_algHom_finiteType_of_isJacobsonRing (algebraMap ℤ K) (RingHom.id K)
    simpa using RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℤ K)
  haveI : Module.Finite ℤ K := by
    first | exact RingHom.finite_algebraMap.mp hf | exact hf | exact?
  have hi : (algebraMap ℤ K).IsIntegral := by
    first | exact hf.isIntegral | exact fun x => Algebra.IsIntegral.isIntegral x | exact?
  have hm := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ K) hi (⊥ : Ideal K)
  have hk : ∃ a : ℤ, a ≠ 0 ∧ algebraMap ℤ K a = 0 := by
    by_contra hn
    have he : Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K) = ⊥ := by
      refine le_antisymm (fun a ha => ?_) bot_le
      change a = 0
      by_contra han
      exact hn ⟨a, han, ha⟩
    rw [he] at hm
    have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.subset_span (by simp)
    have hl : (⊥ : Ideal ℤ) < Ideal.span {(2 : ℤ)} := lt_of_le_of_ne bot_le (by
      intro hh
      rw [← hh] at h2
      change (2 : ℤ) = 0 at h2
      norm_num at h2)
    have ht : Ideal.span {(2 : ℤ)} = ⊤ := by
      first | exact hm.1.2 _ hl | exact hm.1.2 hl | exact hm.out.2 _ hl | exact hm.out.2 hl
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by simp [ht]
    have hd : (2 : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp h1
    norm_num at hd
  obtain ⟨a, ha, haz⟩ := hk
  apply Module.finite_of_fg_torsion
  intro x
  have hreg : a ∈ nonZeroDivisors ℤ := by
    first | exact mem_nonZeroDivisors_iff_ne_zero.mpr ha | simpa using ha
  have hx : a • x = 0 := by
    simp only [zsmul_eq_mul, show (a : K) = 0 from haz, zero_mul]
  first | exact ⟨⟨a, hreg⟩, hx⟩ | exact ⟨a, hreg, hx⟩ | exact ⟨a, ha, hx⟩

theorem finite_residue (B : Type) [CommRing B] [Nontrivial B] [Algebra.FiniteType ℤ B] :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (B →+* K) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  letI := hm
  letI := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℤ (B ⧸ m) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  haveI : Finite (B ⧸ m) := finite_field_of_finiteType_int _
  exact ⟨B ⧸ m, inferInstance, Fintype.ofFinite _, ⟨Ideal.Quotient.mk m⟩⟩

theorem map_subst {R S α β : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (u : α → MvPolynomial β R) (p : MvPolynomial α R) :
    map h (aeval u p) = aeval (fun i => map h (u i)) (map h p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, hp]

theorem eval_subst {K α β : Type} [Field K] (x : β → K)
    (u : α → MvPolynomial β K) (p : MvPolynomial α K) :
    eval x (aeval u p) = eval (fun i => eval x (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

noncomputable def liftPoly {α R : Type} [CommRing R] (p : MvPolynomial α R) :
    MvPolynomial (Option α) R := aeval (fun i => X (some i)) p

theorem slice_swap {α A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial α ℂ) :
    ∃ u : Option α → MvPolynomial (Option α) ℂ,
      u none = liftPoly (e Polynomial.X) ∧ ∀ i, aeval u (u i) = X i := by
  let R := MvPolynomial (Option α) ℂ
  let inc : MvPolynomial α ℂ →ₐ[ℂ] R := aeval (fun i => X (some i))
  let c : A →ₐ[ℂ] R := (inc.comp e.toAlgHom).comp Polynomial.CAlgHom
  let T : Polynomial A →ₐ[ℂ] R :=
    Polynomial.eval₂AlgHom c (X none) (fun _ => Commute.all _ _)
  let h := T.comp e.symm.toAlgHom
  let u : Option α → R
    | none => inc (e Polynomial.X)
    | some i => h (X i)
  let U : R →ₐ[ℂ] R := aeval u
  have incX (i : α) : inc (X i) = X (some i) := aeval_X _ _
  have UX (i : Option α) : U (X i) = u i := aeval_X _ _
  have TX : T Polynomial.X = X none := by simp [T, Polynomial.eval₂AlgHom_apply]
  have TC (a : A) : T (Polynomial.C a) = inc (e (Polynomial.C a)) := by
    change T (Polynomial.C a) = c a
    simp [T, Polynomial.eval₂AlgHom_apply]
  have hE (p : Polynomial A) : h (e p) = T p := by
    change T (e.symm (e p)) = T p
    rw [e.symm_apply_apply]
  have UI : U.comp inc = h := by
    apply MvPolynomial.algHom_ext
    intro i
    change U (inc (X i)) = h (X i)
    rw [incX, UX]
  have ui (p : MvPolynomial α ℂ) : U (inc p) = h p := DFunLike.congr_fun UI p
  have UT : U.comp T = inc.comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro a
      change U (T (Polynomial.C a)) = inc (e (Polynomial.C a))
      rw [TC, ui, hE, TC]
    · change U (T Polynomial.X) = inc (e Polynomial.X)
      rw [TX, UX]
  refine ⟨u, rfl, ?_⟩
  intro i
  cases i with
  | none =>
    change U (inc (e Polynomial.X)) = X none
    rw [ui, hE, TX]
  | some j =>
    change U (T (e.symm (X j))) = X (some j)
    have ut (p : Polynomial A) : U (T p) = inc (e p) := DFunLike.congr_fun UT p
    rw [ut, e.apply_symm_apply, incX]

theorem swap_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (s : X → K) (e : X × K ≃ X × K) (he : ∀ p, s (e p).1 = p.2) :
    Fintype.card X = Fintype.card {x // s x = 0} * Fintype.card K := by
  let S := {x // s x = 0}
  let u (z : S × K) : X × K := (z.1.1, z.2)
  have hz (z : S × K) : (e.symm (u z)).2 = 0 := by
    rw [← he, e.apply_symm_apply]
    exact z.1.2
  let d : X ≃ S × K :=
    { toFun := fun x => (⟨(e (x,0)).1, he (x,0)⟩, (e (x,0)).2)
      invFun := fun z => (e.symm (u z)).1
      left_inv := fun x => by
        change (e.symm (e (x,0))).1 = x
        rw [e.symm_apply_apply]
      right_inv := fun z => by
        have hpair : ((e.symm (u z)).1, (0 : K)) = e.symm (u z) :=
          Prod.ext rfl (hz z).symm
        have hh := (congrArg e hpair).trans (e.apply_symm_apply (u z))
        apply Prod.ext
        · exact Subtype.ext (congrArg (fun p : X × K => p.1) hh)
        · exact congrArg (fun p : X × K => p.2) hh }
  simpa only [Fintype.card_prod] using Fintype.card_congr d

abbrev Base (ι K : Type) := (ι → K) × K
abbrev V (ι : Type) := Option (Option (Option ι))

def extendPt {α K : Type} (x : α → K) (z : K) : Option α → K
  | none => z
  | some i => x i

private def pack {ι K : Type} : (Base ι K × K) × K ≃ (V ι → K) where
  toFun p := extendPt (extendPt (extendPt p.1.1.1 p.1.1.2) p.1.2) p.2
  invFun x := (((fun i => x (some (some (some i))), x (some (some none))), x (some none)), x none)
  left_inv _ := rfl
  right_inv x := by
    funext i
    rcases i with _ | i
    · rfl
    rcases i with _ | i
    · rfl
    rcases i with _ | i <;> rfl

noncomputable def torusSlice {ι R : Type} [Fintype ι] [CommRing R]
    (G : MvPolynomial (Option ι) R) : MvPolynomial (Option (Option ι)) R :=
  ((∏ i : ι, X (some (some i))) * X (some none) - 1) * X none + liftPoly G

noncomputable def value {ι K : Type} [Fintype ι] [Field K]
    (G : MvPolynomial (Option ι) K) (p : Base ι K × K) : K :=
  ((∏ i, p.1.1 i) * p.1.2 - 1) * p.2 + eval (extendPt p.1.1 p.1.2) G

private theorem map_shape {ι R K : Type} [Fintype ι] [CommRing R] [CommRing K]
    (h : R →+* K) (G : MvPolynomial (Option ι) R) :
    map h (liftPoly (torusSlice G)) = liftPoly (torusSlice (map h G)) := by
  simp only [liftPoly, torusSlice, map_subst, map_add, map_mul, map_sub, map_one, map_prod, map_X]

private theorem eval_shape {ι K : Type} [Fintype ι] [Field K]
    (g : MvPolynomial (Option ι) K) (p : (Base ι K × K) × K) :
    eval (pack p) (liftPoly (torusSlice g)) = value g p.1 := by
  simp only [liftPoly, torusSlice, eval_subst, map_add, map_mul, map_sub, map_one, map_prod, eval_X]
  rfl

theorem specialization_count {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Option (Option ι)) ℂ)
    (G : MvPolynomial (Option ι) ℂ) (hs : e Polynomial.X = torusSlice G) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (g : MvPolynomial (Option ι) K),
      Fintype.card {p : Base ι K × K // value g p = 0} = Fintype.card (Base ι K) := by
  classical
  obtain ⟨u, hu0, hu⟩ := slice_swap e
  let S := (Finset.univ.biUnion fun i => (u i).coeffs) ∪ G.coeffs
  let B := Algebra.adjoin ℤ (S : Set ℂ)
  haveI : Algebra.FiniteType ℤ B := B.fg_iff_finiteType.mp ⟨S, rfl⟩
  have hlift {α : Type} (p : MvPolynomial α ℂ) (hp : ∀ c ∈ p.coeffs, c ∈ S) :
      ∃ q : MvPolynomial α B, map B.val.toRingHom q = p := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c, Algebra.subset_adjoin (hp c hc)⟩, rfl⟩
  choose v hv using fun i => hlift (u i) (fun c hc =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩))
  obtain ⟨g, hg⟩ := hlift G (fun c hc => Finset.mem_union_right _ hc)
  have hinj := MvPolynomial.map_injective (σ := V ι) B.val.toRingHom Subtype.val_injective
  have hvv (i : V ι) : aeval v (v i) = X i := by
    apply hinj
    rw [map_subst, show (fun j => map B.val.toRingHom (v j)) = u from funext hv, hv, hu, map_X]
  have hvs : v none = liftPoly (torusSlice g) := by
    apply hinj
    rw [hv, hu0, hs, map_shape, hg]
  obtain ⟨K, iK, fK, ⟨φ⟩⟩ := finite_residue B
  letI := iK
  letI := fK
  let w := fun i => map φ (v i)
  have hw (i : V ι) : aeval w (w i) = X i := by
    rw [← map_X (f := φ) i, ← hvv i, map_subst]
  let T := fun (x : V ι → K) i => eval x (w i)
  have hT (x : V ι → K) : T (T x) = x := by
    funext i
    change eval (fun j => eval x (w j)) (w i) = x i
    rw [← eval_subst, hw, eval_X]
  let E : (V ι → K) ≃ (V ι → K) := ⟨T, T, hT, hT⟩
  let d := (pack (ι := ι) (K := K)).trans (E.trans pack.symm)
  have hd (p : (Base ι K × K) × K) : (d p).2 = value (map φ g) p.1 := by
    change eval (pack p) (map φ (v none)) = _
    rw [hvs, map_shape, eval_shape]
  have H := swap_count (value (map φ g)) d.symm (fun p =>
    (hd (d.symm p)).symm.trans (congrArg (fun z : (Base ι K × K) × K => z.2) (d.apply_symm_apply p)))
  rw [Fintype.card_prod] at H
  refine ⟨K, iK, fK, inferInstance, map φ g, ?_⟩
  exact mul_right_cancel₀ (Nat.ne_of_gt Fintype.card_pos) H.symm

private theorem card_indicator {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    Fintype.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  classical
  calc
    _ = (Finset.univ.filter p).card := Fintype.card_of_subtype _ (by simp)
    _ = _ := by simp

private theorem linear_count {K : Type} [Field K] [Fintype K] [DecidableEq K] (a b : K) :
    Fintype.card {y : K // a*y+b=0} + (if a=0 then 1 else 0) =
      1 + Fintype.card K * (if a=0 ∧ b=0 then 1 else 0) := by
  rw [card_indicator]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0 <;> simp [hb, Nat.add_comm]
  · have he (y : K) : a*y+b=0 ↔ y=(-b)/a := by
      rw [eq_div_iff ha]
      constructor <;> intro h <;> linear_combination h
    simp [he, ha]

theorem hypersurface_count {X K : Type} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    (F G : X → K) :
    Fintype.card {p : X × K // F p.1 * p.2 + G p.1 = 0} +
      Fintype.card {x : X // F x = 0} =
    Fintype.card X + Fintype.card K * Fintype.card {x : X // F x = 0 ∧ G x = 0} := by
  classical
  let e : {p : X × K // F p.1 * p.2 + G p.1 = 0} ≃
      (Σ x : X, {y : K // F x * y + G x = 0}) :=
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p => ⟨(p.1,p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, card_indicator (fun x => F x = 0),
    card_indicator (fun x => F x = 0 ∧ G x = 0), Finset.mul_sum]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    using Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => linear_count (F x) (G x))

theorem torus_card {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
    [DecidableEq K] :
    Fintype.card {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} =
      (Fintype.card K - 1) ^ Fintype.card ι := by
  classical
  let e : {p : (ι → K) × K // (∏ i, p.1 i) * p.2 - 1 = 0} ≃ (ι → Kˣ) :=
    { toFun := fun p i => Units.mk0 (p.1.1 i) (by
        intro hi
        have hp := sub_eq_zero.mp p.2
        have hz : (∏ j, p.1.1 j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        simp [hz] at hp)
      invFun := fun u => ⟨(fun i => (u i : K), (∏ i, (u i : K))⁻¹), by
        have hn : (∏ i, (u i : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
        simp [hn]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (∏ i, p.1.1 i)⁻¹ = p.1.2
          have hp := sub_eq_zero.mp p.2
          have hn : (∏ i, p.1.1 i) ≠ 0 := by intro h; simp [h] at hp
          apply mul_left_cancel₀ hn
          simpa [hn] using hp.symm
      right_inv := fun _ => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_units]

theorem no_torus_slice {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Option (Option ι)) ℂ)
    (G : MvPolynomial (Option ι) ℂ) : e Polynomial.X ≠ torusSlice G := by
  intro hs
  obtain ⟨K, iK, fK, dK, g, he⟩ := specialization_count e G hs
  letI := iK
  letI := fK
  letI := dK
  let F : Base ι K → K := fun x => (∏ i, x.1 i) * x.2 - 1
  let G' : Base ι K → K := fun x => eval (extendPt x.1 x.2) g
  have h := hypersurface_count F G'
  change Fintype.card {p : Base ι K × K // F p.1 * p.2 + G' p.1 = 0} = _ at he
  rw [he, Nat.add_left_cancel_iff] at h
  have ht := torus_card (ι := ι) (K := K)
  change Fintype.card {p // F p = 0} = _ at ht
  have hdv : Fintype.card K ∣ (Fintype.card K - 1) ^ Fintype.card ι :=
    ⟨_, ht.symm.trans h⟩
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (ne_of_gt hq)
  have hd : p ∣ Fintype.card K - 1 := hp.dvd_of_dvd_pow (hpq.trans hdv)
  have hn := Nat.dvd_sub hpq hd
  rw [show Fintype.card K - (Fintype.card K - 1) = 1 by omega] at hn
  exact hp.not_dvd_one hn

end TorusDescent



end Problem
