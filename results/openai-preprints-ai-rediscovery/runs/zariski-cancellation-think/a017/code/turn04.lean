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

open MvPolynomial

noncomputable section

set_option maxHeartbeats 1800000

private abbrev CurveSpace (K : Type) [Field K] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) K

private theorem curve_pos {K : Type} [Field K] {n : ℕ} {f : CurveSpace K n}
    (hf : f ≠ 0) (hu : ¬ IsUnit f) : 0 < f.totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : f.coeff 0 ≠ 0 := fun h => hf (he.trans (by simp [h]))
  apply hu
  simpa only [← he] using (isUnit_iff_ne_zero.mpr hc).map (C : K →+* CurveSpace K n)

private def curvePrepend {α : Type} {n : ℕ} (x : α) (f : Fin n → α) :
    Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨j + 1, hj⟩ => f ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem curve_cons_steps {α : Type} [Preorder α] {n : ℕ}
    (f : Fin (n + 1) → α) (h : ∀ i : Fin n, f i.castSucc < f i.succ)
    (x : α) (hx : x < f 0) :
    ∀ i : Fin (n + 1), curvePrepend x f i.castSucc < curvePrepend x f i.succ := by
  rintro ⟨j, hj⟩
  cases j with
  | zero => exact hx
  | succ j => exact h ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem curve_flag_principal {K : Type} [Field K] (n : ℕ)
    (flag : Fin (n + 1) → PrimeSpectrum (CurveSpace K n))
    (steps : ∀ i : Fin n, flag i.castSucc < flag i.succ) :
    ∃ f ∈ (flag 0).asIdeal, ∀ b ∈ (flag 0).asIdeal, f ∣ b := by
  classical
  let I := (flag 0).asIdeal
  have hI : I.IsPrime := (flag 0).isPrime
  by_cases hex : ∃ k : ℕ, ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = k
  · obtain ⟨f, hf, hf0, hd⟩ := Nat.find_spec hex
    have hmin (g : CurveSpace K n) (hg : g ∈ I) (hg0 : g ≠ 0) :
        f.totalDegree ≤ g.totalDegree := by
      rw [hd]
      exact Nat.find_min' hex ⟨g, hg, hg0, rfl⟩
    have hir : Irreducible f := by
      refine ⟨fun hu => hI.ne_top (I.eq_top_of_isUnit_mem hf hu), ?_⟩
      intro a b hab
      by_contra! hn
      have ha : a ≠ 0 := by intro h; simp [hab, h] at hf0
      have hb : b ≠ 0 := by intro h; simp [hab, h] at hf0
      have hdab := MvPolynomial.totalDegree_mul_of_isDomain ha hb
      rw [← hab] at hdab
      have hapos := curve_pos ha hn.1
      have hbpos := curve_pos hb hn.2
      rcases hI.mem_or_mem (show a * b ∈ I from hab ▸ hf) with hm | hm
      · have := hmin a hm ha
        omega
      · have := hmin b hm hb
        omega
    let L : Ideal (CurveSpace K n) := Ideal.span {f}
    have hfL : f ∈ L := Ideal.subset_span (by simp)
    have hL0 : (⊥ : Ideal (CurveSpace K n)) < L := by
      apply bot_lt_iff_ne_bot.mpr
      intro he
      rw [he] at hfL
      exact hf0 hfL
    have hL : L.IsPrime := (Ideal.span_singleton_prime hf0).mpr hir.prime
    have hLI : L ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf)
    have heq : L = I := by
      by_contra hn
      let t : PrimeSpectrum (CurveSpace K n) := ⟨L, hL⟩
      let z : PrimeSpectrum (CurveSpace K n) := ⟨⊥, inferInstance⟩
      have ht : t < flag 0 := show L < I from lt_of_le_of_ne hLI hn
      have hz : z < curvePrepend t flag 0 := hL0
      let c : LTSeries (PrimeSpectrum (CurveSpace K n)) :=
        { length := n + 2
          toFun := curvePrepend z (curvePrepend t flag)
          step := curve_cons_steps _ (curve_cons_steps flag steps t ht) z hz }
      have hb : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (CurveSpace K n) :=
        le_iSup_of_le c (by rfl)
      have hdimen : ringKrullDim (CurveSpace K n) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        simp [CurveSpace, MvPolynomial.ringKrullDim_of_isNoetherianRing]
      rw [hdimen] at hb
      have himp : n + 2 ≤ n + 1 := by
        first
        | exact WithTop.coe_le_coe.mp (WithBot.coe_le_coe.mp hb)
        | exact_mod_cast hb
      omega
    refine ⟨f, hf, fun b hb => Ideal.mem_span_singleton.mp ?_⟩
    change b ∈ L
    rw [heq]
    exact hb
  · refine ⟨0, I.zero_mem, fun b hb => ?_⟩
    by_cases h : b = 0
    · simp [h]
    · exact (hex ⟨_, b, hb, h, rfl⟩).elim

private theorem curve_ker_prime {R S : Type} [CommRing R] [CommRing S] [IsDomain S]
    (F : R →+* S) : (RingHom.ker F).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : R) ∈ RingHom.ker F := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero ((map_one F).symm.trans (show F 1 = 0 from h1))
  · intro a b hab
    change F a = 0 ∨ F b = 0
    exact mul_eq_zero.mp ((map_mul F a b).symm.trans (show F (a * b) = 0 from hab))

private theorem curve_fiber_principal {K : Type} [Field K] {n : ℕ}
    (F : CurveSpace K n →+* MvPolynomial (Fin n) K)
    (t : Fin n → CurveSpace K n) (ht : ∀ j, F (t j) = X j) :
    ∃ f ∈ RingHom.ker F, ∀ b ∈ RingHom.ker F, f ∣ b := by
  classical
  let T := MvPolynomial (Fin n) K
  let H (k : ℕ) : T →ₐ[K] T := aeval fun j => if j.val < k then 0 else X j
  have hX (k : ℕ) (j : Fin n) : H k (X j) = if j.val < k then 0 else X j :=
    aeval_X _ _
  have hcomp (k : ℕ) : (H (k + 1)).comp (H k) = H (k + 1) := by
    apply MvPolynomial.algHom_ext
    intro j
    change H (k + 1) (H k (X j)) = H (k + 1) (X j)
    by_cases h : j.val < k
    · simp [hX, h, Nat.lt_succ_of_lt h]
    · simp [hX, h]
  let J (k : ℕ) := RingHom.ker ((H k).toRingHom.comp F)
  have hJ (i : Fin n) : J i.val < J (i.val + 1) := by
    refine lt_of_le_of_ne (fun p hp => ?_) ?_
    · have he := DFunLike.congr_fun (hcomp i.val) (F p)
      change H (i.val + 1) (H i.val (F p)) = H (i.val + 1) (F p) at he
      change H (i.val + 1) (F p) = 0
      rw [← he, show H i.val (F p) = 0 from hp, map_zero]
    · intro he
      have hm : t i ∈ J (i.val + 1) := by
        change H (i.val + 1) (F (t i)) = 0
        simp [ht, hX]
      rw [← he] at hm
      have hz : H i.val (F (t i)) = 0 := hm
      have hx : (X i : T) = 0 := by simpa [ht, hX] using hz
      have h10 : (1 : K) = 0 := by
        simpa only [MvPolynomial.eval_X, map_zero] using
          congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : K))) hx
      exact one_ne_zero h10
  let flag (i : Fin (n + 1)) : PrimeSpectrum (CurveSpace K n) :=
    ⟨J i.val, curve_ker_prime _⟩
  obtain ⟨f, hf, hd⟩ := curve_flag_principal n flag (fun i => hJ i)
  have h0 : H 0 = AlgHom.id K T := by
    apply MvPolynomial.algHom_ext
    intro j
    change H 0 (X j) = X j
    simp [hX]
  have hJ0 : J 0 = RingHom.ker F := by
    ext a
    change H 0 (F a) = 0 ↔ F a = 0
    rw [h0] <;> rfl
  change f ∈ J 0 at hf
  change ∀ b ∈ J 0, f ∣ b at hd
  rw [hJ0] at hf hd
  exact ⟨f, hf, hd⟩

private theorem curve_hopfian {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : R →+* R) (hs : Function.Surjective F) : Function.Injective F := by
  have hmono : StrictMono (Ideal.comap F) := by
    intro U V hUV
    refine lt_of_le_of_ne (fun _ ha => hUV.le ha) ?_
    intro h
    apply hUV.ne
    ext t
    obtain ⟨a, rfl⟩ := hs t
    exact SetLike.ext_iff.mp h a
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := IsNoetherian.wellFoundedGT
  have hn (U : Ideal R) : ¬ U < Ideal.comap F U := by
    induction U using hw.induction with
    | h U ih => exact fun h => ih _ h (hmono h)
  have hbot : Ideal.comap F ⊥ = ⊥ := by
    by_contra hh
    exact hn ⊥ (bot_lt_iff_ne_bot.mpr hh)
  intro a b hab
  have hh : a - b ∈ Ideal.comap F ⊥ := by
    change F (a - b) = 0
    simp [hab]
  rw [hbot] at hh
  exact sub_eq_zero.mp hh

theorem stable_cancellation_one_over_field (K : Type) [Field K] (n : ℕ)
    (A : Type) [CommRing A] [Algebra K A]
    (e : MvPolynomial (Fin n) A ≃ₐ[K] MvPolynomial (Fin (n + 1)) K) :
    Nonempty (A ≃ₐ[K] MvPolynomial (Fin 1) K) := by
  classical
  let ι : A →ₐ[K] CurveSpace K n := e.toAlgHom.comp (IsScalarTower.toAlgHom K A _)
  have hi : Function.Injective ι := by
    intro a b h
    change e (C a) = e (C b) at h
    exact MvPolynomial.C_injective (Fin n) A (e.injective h)
  let ε : CurveSpace K n →ₐ[K] K := MvPolynomial.aeval (fun _ => 0)
  let χ := ε.comp ι
  let F : CurveSpace K n →+* MvPolynomial (Fin n) K :=
    (MvPolynomial.map χ.toRingHom).comp e.symm.toAlgHom.toRingHom
  obtain ⟨f, hf, hdiv⟩ := curve_fiber_principal F (fun i => e (X i)) (by
    intro i
    change MvPolynomial.map χ.toRingHom (e.symm (e (X i))) = X i
    simp)
  let ρ : MvPolynomial (Fin n) A →+* A := MvPolynomial.eval (fun _ => 0)
  let p := ρ (e.symm f)
  have hnat (q : MvPolynomial (Fin n) A) :
      χ (ρ q) = MvPolynomial.eval (fun _ => (0 : K)) (MvPolynomial.map χ.toRingHom q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [ρ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp [ρ]
  have hp : χ p = 0 := by
    calc
      χ p = MvPolynomial.eval (fun _ => (0 : K)) (F f) := hnat _
      _ = 0 := by rw [show F f = 0 from hf, map_zero]
  have hcoeff (a : A) : p ∣ a - algebraMap K A (χ a) := by
    let d := a - algebraMap K A (χ a)
    have hd : χ d = 0 := by simp [d]
    have hmem : ι d ∈ RingHom.ker F := by
      change MvPolynomial.map χ.toRingHom (e.symm (e (C d))) = 0
      rw [e.symm_apply_apply, MvPolynomial.map_C, show χ.toRingHom d = 0 from hd, map_zero]
    obtain ⟨q, hq⟩ := hdiv _ hmem
    change e (C d) = f * q at hq
    have hh : C d = e.symm f * e.symm q := by
      simpa only [e.symm_apply_apply, map_mul] using congrArg e.symm hq
    refine ⟨ρ (e.symm q), ?_⟩
    change d = ρ (e.symm f) * ρ (e.symm q)
    simpa [ρ] using congrArg ρ hh
  let g : MvPolynomial (Fin 1) K →ₐ[K] A := aeval fun _ => p
  have hgen : ∀ k (a : A), (ι a).totalDegree = k → ∃ z, g z = a := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih a hk
    by_cases ha : a = algebraMap K A (χ a)
    · exact ⟨C (χ a), (g.commutes _).trans ha.symm⟩
    obtain ⟨b, hb⟩ := hcoeff a
    have hne : ι p * ι b ≠ 0 := by
      rw [← map_mul, ← hb]
      intro hh
      exact ha (sub_eq_zero.mp (hi (hh.trans (map_zero ι).symm)))
    have hp0 : ι p ≠ 0 := fun h => hne (by simp [h])
    have hb0 : ι b ≠ 0 := fun h => hne (by simp [h])
    have hpu : ¬ IsUnit (ι p) := by
      intro hu
      have hh := hu.map ε.toRingHom
      change IsUnit (χ p) at hh
      simp [hp] at hh
    have hpos := curve_pos hp0 hpu
    have hd := MvPolynomial.totalDegree_mul_of_isDomain hp0 hb0
    have hle : (ι p * ι b).totalDegree ≤ (ι a).totalDegree := by
      rw [← map_mul, ← hb, map_sub, ι.commutes]
      change (ι a - C (χ a)).totalDegree ≤ _
      simpa [sub_eq_add_neg, map_neg] using MvPolynomial.totalDegree_add (ι a) (C (-χ a))
    obtain ⟨u, hu⟩ := ih (ι b).totalDegree (by omega) b rfl
    refine ⟨C (χ a) + X 0 * u, ?_⟩
    have hgC : g (C (χ a)) = algebraMap K A (χ a) := g.commutes _
    have hgX : g (X 0) = p := MvPolynomial.aeval_X _ _
    rw [map_add, map_mul, hgC, hgX, hu, ← hb]
    abel
  have hg : Function.Surjective g := fun a => hgen _ a rfl
  let E₁ : CurveSpace K n ≃ₐ[K] MvPolynomial (Fin n ⊕ Fin 1) K :=
    MvPolynomial.renameEquiv K (finSumFinEquiv : (Fin n ⊕ Fin 1) ≃ Fin (n + 1)).symm
  let E₂ : MvPolynomial (Fin n ⊕ Fin 1) K ≃ₐ[K]
      MvPolynomial (Fin n) (MvPolynomial (Fin 1) K) := by
    first
    | exact MvPolynomial.sumAlgEquiv _ _ _
    | exact MvPolynomial.sumAlgEquiv _ _
    | exact MvPolynomial.sumAlgEquiv _
  let E := E₁.trans E₂
  let m : MvPolynomial (Fin n) (MvPolynomial (Fin 1) K) →+* MvPolynomial (Fin n) A :=
    MvPolynomial.map g.toRingHom
  have hm : Function.Surjective m := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨b, hb⟩ := hg a
      refine ⟨C b, ?_⟩
      change MvPolynomial.map g.toRingHom (C b) = C a
      rw [MvPolynomial.map_C, show g.toRingHom b = a from hb]
    | add p q hp hq =>
      obtain ⟨x, rfl⟩ := hp
      obtain ⟨y, rfl⟩ := hq
      exact ⟨x + y, map_add m _ _⟩
    | mul_X q i hq =>
      obtain ⟨x, rfl⟩ := hq
      exact ⟨x * X i, by simp [m]⟩
  let G := e.toAlgHom.toRingHom.comp (m.comp E.toAlgHom.toRingHom)
  have hG := curve_hopfian G (e.surjective.comp (hm.comp E.surjective))
  have hmi : Function.Injective m := by
    intro x y h
    apply E.symm.injective
    apply hG
    change e (m (E (E.symm x))) = e (m (E (E.symm y)))
    simp only [E.apply_symm_apply, h]
  have hgi : Function.Injective g := by
    intro a b hab
    apply MvPolynomial.C_injective (Fin n) (MvPolynomial (Fin 1) K)
    apply hmi
    change MvPolynomial.map g.toRingHom (C a) = MvPolynomial.map g.toRingHom (C b)
    rw [MvPolynomial.map_C, MvPolynomial.map_C, show g.toRingHom a = g.toRingHom b from hab]
  exact ⟨(AlgEquiv.ofBijective g ⟨hgi, hg⟩).symm⟩

theorem stable_cancellation_one_unrestricted (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : MvPolynomial (Fin n) A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :=
  stable_cancellation_one_over_field ℂ n A e

end



end Problem
