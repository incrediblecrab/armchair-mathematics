import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

-- library carried over from zariski-cancellation-v3-r1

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

namespace SixfoldTransitivity

@[ext] structure Pt (R : Type*) where
  x : R
  y : R
  z : R
  h : R
  t : R
  u : R
  v : R

variable {R : Type*} [CommRing R]

def a (p : Pt R) := p.x*p.z - p.y^2
def b (p : Pt R) := p.x*p.h^2 - 2*p.y*p.z*p.h + p.z^3
def rho (p : Pt R) := p.x*p.h - p.y*p.z
def equation (p : Pt R) := a p*p.u + b p*p.v - p.t - rho p*p.t^2

private def us (s : R) (p : Pt R) : Pt R :=
  {p with t := p.t + a p*s, u := p.u + s*(1 + rho p*(2*p.t + a p*s))}

private def vs (s : R) (p : Pt R) : Pt R :=
  {p with t := p.t + b p*s, v := p.v + s*(1 + rho p*(2*p.t + b p*s))}

private def cub (s : R) (p : Pt R) : Pt R :=
  {p with
    y := p.y + p.x*s
    z := p.z + 2*p.y*s + p.x*s^2
    h := p.h + 3*p.z*s + 3*p.y*s^2 + p.x*s^3
    u := p.u + s*(2*p.t^2 - (4*p.h + 6*p.z*s + 4*p.y*s^2 + p.x*s^3)*p.v)}

private def hs (s : R) (p : Pt R) : Pt R :=
  {p with h := p.h + a p*s,
          u := p.u + s*(p.x*p.t^2 - (2*rho p + p.x*a p*s)*p.v)}

private def bs (s : R) (p : Pt R) : Pt R :=
  let k := b p*s
  {p with
    x := p.x + 2*p.z*k
    y := p.y + p.h*k
    v := p.v + s*(p.z*p.h*p.t^2 - (2*(p.z^2-p.y*p.h)-p.h^2*k)*p.u)}

private def K (p : Pt R) := p.z*p.u + p.h^2*p.v - p.h*p.t^2
private def B (p : Pt R) :=
  p.v*p.z^3 + p.y*p.z*(p.t^2-2*p.h*p.v) - p.y^2*p.u - p.t

private theorem split_eq (p : Pt R) : equation p = p.x*K p + B p := by
  simp only [equation, a, b, rho, K, B]
  ring

private def diff (h y v z t k i j : R) : R :=
  v*i*((z+k*i)^2 + (z+k*i)*z + z^2) +
  y*(i*((t+k*j)^2-2*h*v) + z*j*(2*t+k*j)) - j

private def shift (k i j : R) (p : Pt R) : Pt R :=
  {p with x := p.x - diff p.h p.y p.v p.z p.t k i j,
          z := p.z + k*i, t := p.t + k*j}

private theorem B_shift (k i j : R) (p : Pt R) :
    B (shift k i j p) = B p + k*diff p.h p.y p.v p.z p.t k i j := by
  simp only [B, shift, diff]
  ring

set_option maxHeartbeats 1500000 in
private theorem shift_add (k i j c d : R) (p : Pt R) :
    shift k c d (shift k i j p) = shift k (i+c) (j+d) p := by
  apply Pt.ext <;> simp only [shift, diff] <;> ring

private def dz (s : R) (p : Pt R) := p.h*s*(2*p.t + K p*(s*p.u))
private def extra (s : R) (p : Pt R) := shift (K p) (dz s p) (s*p.u) p

private theorem K_extra (s : R) (p : Pt R) : K (extra s p) = K p := by
  simp only [K, extra, shift, dz]
  ring

private theorem extra_add (s r : R) (p : Pt R) :
    extra (s+r) p = extra r (extra s p) := by
  have hdz : dz (s+r) p = dz s p + dz r (extra s p) := by
    simp only [dz, K_extra]
    change _ = _ + p.h*r*(2*(p.t + K p*(s*p.u)) + K p*(r*p.u))
    ring
  calc
    _ = shift (K p) (dz s p + dz r (extra s p)) (s*p.u + r*p.u) p := by
      change shift (K p) (dz (s+r) p) ((s+r)*p.u) p = _
      rw [hdz, add_mul]
    _ = shift (K p) (dz r (extra s p)) (r*p.u) (extra s p) :=
      (shift_add _ _ _ _ _ _).symm
    _ = extra r (extra s p) := by
      change _ = shift (K (extra s p)) _ _ _
      rw [K_extra]; rfl

private theorem extra_preserves (s : R) (p : Pt R) : equation (extra s p) = equation p := by
  rw [split_eq (extra s p), split_eq p, K_extra]
  change (p.x - diff p.h p.y p.v p.z p.t (K p) (dz s p) (s*p.u))*K p +
    B (shift (K p) (dz s p) (s*p.u) p) = _
  rw [B_shift]
  ring

inductive Motion | U | V | Cubic | H | Shear | Extra

def move (m : Motion) (s : R) (p : Pt R) : Pt R :=
  match m with
  | .U => us s p
  | .V => vs s p
  | .Cubic => cub s p
  | .H => hs s p
  | .Shear => bs s p
  | .Extra => extra s p

theorem move_zero (m : Motion) (p : Pt R) : move m 0 p = p := by
  cases m <;> apply Pt.ext <;> simp [move, us, vs, cub, hs, bs, extra, shift, dz, diff]

set_option maxHeartbeats 4000000 in
theorem move_add (m : Motion) (s r : R) (p : Pt R) :
    move m (s+r) p = move m r (move m s p) := by
  cases m
  all_goals first
    | exact extra_add s r p
    | apply Pt.ext <;> simp only [move, us, vs, cub, hs, bs, a, b, rho] <;> ring

set_option maxHeartbeats 4000000 in
theorem move_preserves (m : Motion) (s : R) (p : Pt R) :
    equation (move m s p) = equation p := by
  cases m
  all_goals first
    | exact extra_preserves s p
    | simp only [move, equation, us, vs, cub, hs, bs, a, b, rho] <;> ring

inductive Walk : Pt ℂ → Pt ℂ → Prop where
  | nil (p) : Walk p p
  | step (m : Motion) (s : ℂ) {p q} : Walk (move m s p) q → Walk p q

def center : Pt ℂ := ⟨1,0,1,0,0,0,0⟩

private def BaseOK (x y z h : ℂ) : Prop :=
  ∀ t u v : ℂ, equation (Pt.mk x y z h t u v) = 0 →
    Walk (Pt.mk x y z h t u v) center

private theorem atBase (p : Pt ℂ) (H : BaseOK p.x p.y p.z p.h)
    (he : equation p = 0) : Walk p center := H p.t p.u p.v he

private theorem canonical : BaseOK 1 0 1 0 := by
  intro t u v he
  have ht : t = u+v := by
    simp only [equation, a, b, rho] at he
    linear_combination -he
  subst t
  apply Walk.step .U (-u)
  apply Walk.step .V (-v)
  have E : move .V (-v) (move .U (-u) (Pt.mk 1 0 1 0 (u+v) u v)) = center := by
    apply Pt.ext <;> simp only [move, us, vs, center, a, b, rho] <;> ring
  rw [E]
  exact .nil _

private theorem viaC {x y z h : ℂ} (s : ℂ)
    (H : BaseOK x (y+x*s) (z+2*y*s+x*s^2) (h+3*z*s+3*y*s^2+x*s^3)) :
    BaseOK x y z h := by
  intro t u v he
  let p := Pt.mk x y z h t u v
  exact .step .Cubic s (atBase (cub s p) H ((move_preserves .Cubic s p).trans he))

private theorem viaH {x y z h h' : ℂ} (ha : x*z-y^2 ≠ 0) (H : BaseOK x y z h') :
    BaseOK x y z h := by
  intro t u v he
  let p := Pt.mk x y z h t u v
  let s := (h'-h)/(x*z-y^2)
  apply Walk.step .H s
  apply atBase _ ?_ ((move_preserves .H s p).trans he)
  change BaseOK x y z (h+(x*z-y^2)*s)
  have E : h+(x*z-y^2)*s = h' := by dsimp [s]; field_simp [ha] <;> ring
  rwa [E]

private theorem viaX {x x' y z : ℂ} (hz : z ≠ 0) (H : BaseOK x' y z 0) :
    BaseOK x y z 0 := by
  intro t u v he
  let p := Pt.mk x y z 0 t u v
  let s := (x'-x)/(2*z*z^3)
  apply Walk.step .Shear s
  apply atBase _ ?_ ((move_preserves .Shear s p).trans he)
  change BaseOK (x+2*z*(b p*s)) (y+0*(b p*s)) z 0
  have hb : b p = z^3 := by simp [b,p]
  have E : x+2*z*(z^3*s) = x' := by dsimp [s]; field_simp [hz] <;> ring
  rwa [hb, E, zero_mul, add_zero]

private theorem genericBase (x y z : ℂ) (hy : y ≠ 0) (hz : z ≠ 0) : BaseOK x y z 0 := by
  apply viaX (x' := 0) hz
  let s := (2-z)/(2*y)
  apply viaC s
  have E : z+2*y*s+0*s^2 = 2 := by dsimp [s]; field_simp [hy] <;> ring
  rw [E]
  simp only [zero_mul, add_zero]
  apply viaH (h' := 0) (by simpa using pow_ne_zero 2 hy)
  apply viaX (x' := y^2) (by norm_num)
  apply viaC (-1/y)
  have E₁ : y+y^2*(-1/y) = 0 := by field_simp [hy] <;> ring
  have E₂ : (2:ℂ)+2*y*(-1/y)+y^2*(-1/y)^2 = 1 := by field_simp [hy] <;> ring
  rw [E₁,E₂]
  apply viaH (h' := 0) (by simpa using pow_ne_zero 2 hy)
  exact viaX one_ne_zero canonical

private theorem fromA {x y z h : ℂ} (ha : x*z-y^2 ≠ 0) : BaseOK x y z h := by
  obtain ⟨s, hprod⟩ : ∃ s : ℂ, (y+x*s)*(z+2*y*s+x*s^2) ≠ 0 := by
    by_contra! H
    have hx₂ : x^2 = 0 := by
      linear_combination (1/6 : ℂ) * (H 2 - 3 * H 1 + 3 * H 0 - H (-1))
    have hx : x = 0 := by simpa using hx₂
    have E₁ := H 1
    have E₀ := H 0
    rw [hx] at E₁ E₀
    have hy₂ : y^2 = 0 := by linear_combination (1/2 : ℂ) * (E₁ - E₀)
    exact ha (by simp [hx,hy₂])
  apply viaC s
  apply viaH (h' := 0)
  · rwa [show x*(z+2*y*s+x*s^2)-(y+x*s)^2 = x*z-y^2 by ring]
  · exact genericBase _ _ _ (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)

private theorem fromB (p : Pt ℂ) (hb : b p ≠ 0) (he : equation p = 0) : Walk p center := by
  obtain ⟨k,hk⟩ : ∃ k : ℂ, a p + 2*(p.z^2-p.y*p.h)*k - p.h^2*k^2 ≠ 0 := by
    by_contra! H
    have hh₂ : p.h^2 = 0 := by
      linear_combination (-1/2 : ℂ) * (H 1 + H (-1) - 2 * H 0)
    have hh : p.h = 0 := by simpa using hh₂
    have E₁ := H 1
    have E₀ := H 0
    rw [hh] at E₁ E₀
    have hz₂ : p.z^2 = 0 := by linear_combination (1/2 : ℂ) * (E₁ - E₀)
    have hz : p.z = 0 := by simpa using hz₂
    exact hb (by simp [b,hh,hz])
  let s := k/b p
  have hbs : b p*s = k := by dsimp [s]; field_simp
  apply Walk.step .Shear s
  apply atBase _ (fromA ?_) ((move_preserves .Shear s p).trans he)
  change a (bs s p) ≠ 0
  have E : a (bs s p) = a p + 2*(p.z^2-p.y*p.h)*k - p.h^2*k^2 := by
    simp only [bs, a, hbs]
    ring
  rwa [E]

private theorem fromTwist (x y z h : ℂ) (hz : z ≠ 0)
    (he : equation (Pt.mk x y z h 0 1 0) = 0) : Walk (Pt.mk x y z h 0 1 0) center := by
  let p := Pt.mk x y z h 0 1 0
  obtain ⟨s,hs'⟩ : ∃ s : ℂ, a (extra s p) ≠ 0 := by
    by_contra! H
    have D (s : ℂ) : a (extra s p) - a (extra (-s) p) = 2*s*(z+h*z^2*s^2) := by
      simp only [p,a,extra,shift,K,dz,diff]
      ring
    have E (s : ℂ) : 0 = 2*s*(z+h*z^2*s^2) := by simpa only [H, sub_self] using D s
    apply hz
    linear_combination (1/12 : ℂ) * (E 2 - 8 * E 1)
  exact .step .Extra s (atBase (extra s p) (fromA hs') ((move_preserves .Extra s p).trans he))

private theorem fromZero (p : Pt ℂ) (ha : a p = 0) (hb : b p = 0)
    (ht : p.t = 0) : Walk p center := by
  apply Walk.step .U (1-p.u)
  have E₁ : move .U (1-p.u) p = Pt.mk p.x p.y p.z p.h 0 1 p.v := by
    apply Pt.ext <;> simp [move,us,ha,ht] <;> ring
  rw [E₁]
  let q := Pt.mk p.x p.y p.z p.h 0 1 p.v
  apply Walk.step .V (-p.v)
  have hqb : b q = 0 := hb
  have E₂ : move .V (-p.v) q = Pt.mk p.x p.y p.z p.h 0 1 0 := by
    apply Pt.ext <;> simp only [move, vs, hqb] <;> simp [q]
  change Walk (move .V (-p.v) q) center
  rw [E₂]
  by_cases hz : p.z = 0
  · have hy : p.y = 0 := by simpa [a,hz] using ha
    rw [hz,hy]
    let o := Pt.mk p.x 0 0 p.h 0 1 0
    apply Walk.step .Extra (1-p.x)
    have E₃ : move .Extra (1-p.x) o = Pt.mk 1 0 0 p.h 0 1 0 := by
      apply Pt.ext <;> simp [move,extra,shift,dz,diff,K,o] <;> ring
    change Walk (move .Extra (1-p.x) o) center
    rw [E₃]
    apply Walk.step .Cubic 1
    have E₄ : move .Cubic 1 (Pt.mk 1 0 0 p.h 0 1 0) = Pt.mk 1 1 1 (p.h+1) 0 1 0 := by
      apply Pt.ext <;> simp [move,cub] <;> ring
    rw [E₄]
    exact fromTwist _ _ _ _ one_ne_zero (by simp [equation,a])
  · apply fromTwist _ _ _ _ hz
    simpa [equation,a] using ha

/-- Every complex point of the sixfold reaches the same point by the six
explicit polynomial additive actions. In particular a rank drop for *all*
locally nilpotent derivations cannot distinguish a special orbit here. -/
theorem sixfold_reaches_center (p : Pt ℂ) (he : equation p = 0) : Walk p center := by
  by_cases ha : a p = 0
  · by_cases hb : b p = 0
    · have hrel : (rho p)^2 = p.x*b p - p.z^2*a p := by
        simp only [a,b,rho]
        ring
      have hr : rho p = 0 := by simpa [ha,hb] using hrel
      exact fromZero p ha hb (by simpa [equation,ha,hb,hr] using he)
    · exact fromB p hb he
  · exact atBase p (fromA ha) he

private theorem walk_append {p q r : Pt ℂ} (H : Walk p q) (G : Walk q r) : Walk p r := by
  induction H with
  | nil => exact G
  | step m s _ ih => exact .step m s (ih G)

private theorem walk_reverse {p q : Pt ℂ} (H : Walk p q) : Walk q p := by
  induction H with
  | nil => exact .nil _
  | @step m s p q _ ih =>
    apply walk_append ih
    apply Walk.step m (-s)
    rw [← move_add, add_neg_cancel, move_zero]
    exact .nil _

theorem sixfold_actions_transitive (p q : Pt ℂ) (hp : equation p = 0) (hq : equation q = 0) :
    Walk p q :=
  walk_append (sixfold_reaches_center p hp) (walk_reverse (sixfold_reaches_center q hq))

end SixfoldTransitivity



end Problem
