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

namespace SixfoldAffine

open MvPolynomial

set_option maxHeartbeats 1500000

private abbrev Plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

private noncomputable def dir {R : Type} [CommRing R] (i j : R) (p : Plane R) :
    Plane R := C i * pderiv 0 p + C j * pderiv 1 p

section
variable {R : Type} [CommRing R]

private theorem dC (i j k : R) : dir i j (C k) = 0 := by simp [dir]
private theorem dX₀ (i j : R) : dir i j (X 0) = C i := by simp [dir, pderiv_X]
private theorem dX₁ (i j : R) : dir i j (X 1) = C j := by simp [dir, pderiv_X]
private theorem dadd (i j : R) (p q : Plane R) :
    dir i j (p + q) = dir i j p + dir i j q := by simp [dir]; ring
private theorem dsub (i j : R) (p q : Plane R) :
    dir i j (p - q) = dir i j p - dir i j q := by simp [dir]; ring
private theorem dmul (i j : R) (p q : Plane R) :
    dir i j (p * q) = dir i j p * q + p * dir i j q := by
  simp only [dir, Derivation.leibniz, smul_eq_mul]
  ring
private theorem dscale (i j k : R) (q : Plane R) :
    dir i j (C k * q) = C k * dir i j q := by rw [dmul, dC, zero_mul, zero_add]
private theorem dsq (i j : R) (q : Plane R) :
    dir i j (q ^ 2) = dir i j q * q + q * dir i j q := by rw [pow_two, dmul]
private theorem dcomm (i j k l : R) (q : Plane R) :
    dir i j (dir k l q) = dir k l (dir i j q) := by
  simp only [dir, map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero]
  rw [pderiv_comm (1 : Fin 2) (0 : Fin 2) q]
  ring

private theorem constant_factor [IsDomain R] {f : Plane R} {c : R}
    (hc : c ≠ 0) (hd : f ∣ C c) : f = C (eval (0 : Fin 2 → R) f) := by
  classical
  obtain ⟨g, hg⟩ := hd
  let L : Plane R →ₐ[R] Polynomial (Plane R) :=
    aeval fun i => Polynomial.C (X i) * Polynomial.X
  have lC (z : R) : L (C z) = Polynomial.C (C z) := L.commutes z
  have lX (i : Fin 2) : L (X i) = Polynomial.C (X i) * Polynomial.X :=
    aeval_X _ _
  have he := congrArg L hg
  rw [lC, map_mul] at he
  have hn : L f * L g ≠ 0 := by rw [← he]; simp [hc]
  have hf : L f ≠ 0 := by intro h; simp [h] at hn
  have hg' : L g ≠ 0 := by intro h; simp [h] at hn
  have hdeg := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hf hg'] at hdeg
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero
    (show (L f).natDegree = 0 by omega)
  have ev (p : Plane R) :
      (L p).eval 1 = p ∧ (L p).eval 0 = C (eval (0 : Fin 2 → R) p) := by
    induction p using MvPolynomial.induction_on with
    | C z => simp [lC]
    | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
    | mul_X p i hp => simp [lX, hp.1, hp.2]
  have h : (L f).eval 1 = (L f).eval 0 := by rw [hconst]; simp
  simpa only [(ev f).1, (ev f).2] using h

private theorem affine_obstruction [IsDomain R] {a b r c l m : R}
    (ha : Prime a) (hab : ¬ a ∣ b) (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hgen : ∀ i : Fin 2, ∃ G : MvPolynomial (Fin 3) R, aeval ![T,p,q] G = X i)
    (h₁ : ∃ e f : R, a = l * e + m * f)
    (h₂ : ∃ g h : R, b = l * g + m * h) :
    ∃ u v : R, 2 * r = a * u + b * v := by
  classical
  obtain ⟨e, f, he⟩ := h₁
  obtain ⟨g, h, hh⟩ := h₂
  have hb : b ≠ 0 := by rintro rfl; exact hab (dvd_zero _)
  have dt (i j : R) : dir i j T = C (l * i + m * j) := by
    simp only [hT, dadd, dC, dscale, dX₀, dX₁, zero_add, map_add, map_mul]
  have dt₀ : dir m (-l) T = 0 := by
    rw [dt, show l * m + m * (-l) = 0 by ring, map_zero]
  have dt₁ : dir e f T = C a := (dt e f).trans (congrArg C he.symm)
  obtain ⟨i, k, hk, hi⟩ :
      ∃ (i : Fin 2) (k : R), k ≠ 0 ∧ dir m (-l) (X i) = C k := by
    by_cases hm : m = 0
    · refine ⟨1, -l, neg_ne_zero.mpr ?_, dX₁ _ _⟩
      intro hl
      exact ha.ne_zero (by simp [he, hl, hm])
    · exact ⟨0, m, hm, dX₀ _ _⟩
  let y : Fin 3 → Plane R := ![T,p,q]
  obtain ⟨G, hG⟩ := hgen i
  have hG' : aeval y G = X i := hG
  have propagate (E : Plane R) (n : R)
      (hp : E ∣ C n * dir m (-l) p) (hq : E ∣ C n * dir m (-l) q) :
      E ∣ C (n * k) := by
    have hy (j : Fin 3) : E ∣ C n * dir m (-l) (y j) := by
      fin_cases j
      · change E ∣ C n * dir m (-l) T
        rw [dt₀, mul_zero]; exact dvd_zero _
      · exact hp
      · exact hq
    have step (z : MvPolynomial (Fin 3) R) : E ∣ C n * dir m (-l) (aeval y z) := by
      induction z using MvPolynomial.induction_on with
      | C t =>
        have hc : aeval y (C t) = C t := (aeval y).commutes t
        rw [hc, dC, mul_zero]; exact dvd_zero _
      | add u v hu hv =>
        rw [map_add, dadd, mul_add]
        exact dvd_add hu hv
      | mul_X u j hu =>
        rw [map_mul, aeval_X, dmul]
        calc
          E ∣ (C n * dir m (-l) (aeval y u)) * y j +
              (C n * dir m (-l) (y j)) * aeval y u :=
            dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left (hy j) _)
          _ = _ := by ring
    calc
      E ∣ C n * dir m (-l) (aeval y G) := step G
      _ = C (n * k) := by rw [hG', hi, map_mul]
  have rel : C a * dir m (-l) p + C b * dir m (-l) q = 0 := by
    calc
      _ = dir m (-l) (C a * p + C b * q) := by rw [dadd, dscale, dscale]
      _ = dir m (-l) (T + C r * T ^ 2) := congrArg _ hF
      _ = 0 := by rw [dadd, dscale, dsq, dt₀]; simp
  have hp : dir m (-l) p ∣ C (b * k) := by
    refine propagate _ b ⟨C b, mul_comm _ _⟩ ⟨-C a, ?_⟩
    linear_combination rel
  have hq : dir m (-l) q ∣ C (a * k) := by
    refine propagate _ a ⟨-C b, ?_⟩ ⟨C a, mul_comm _ _⟩
    linear_combination rel
  have mix (z : Plane R) :
      C b * dir e f z - C a * dir g h z = C (e * h - f * g) * dir m (-l) z := by
    rw [he, hh]
    simp only [dir, map_add, map_sub, map_mul, map_neg]
    ring
  let J (z : Plane R) := eval (0 : Fin 2 → R) (dir e f (dir e f z))
  have strip {z : R} (hz : a ∣ b * z) : a ∣ z := (ha.dvd_or_dvd hz).resolve_left hab
  have square_dvd (z : Plane R)
      (hz : dir m (-l) z = C (eval (0 : Fin 2 → R) (dir m (-l) z))) : a ^ 2 ∣ J z := by
    let H (i j k l : R) := eval (0 : Fin 2 → R) (dir i j (dir k l z))
    have eqn (i j : R) : b * H i j e f = a * H i j g h := by
      have hz' : dir i j (dir m (-l) z) = 0 :=
        (congrArg (dir i j) hz).trans (dC i j _)
      have hd := congrArg (dir i j) (mix z)
      simp only [dsub, dscale, hz', mul_zero, sub_eq_zero] at hd
      simpa only [H, map_mul, eval_C] using congrArg (eval (0 : Fin 2 → R)) hd
    have hs : H g h e f = H e f g h := congrArg (eval (0 : Fin 2 → R)) (dcomm g h e f z)
    have h0 := eqn e f
    have h1 := eqn g h
    rw [hs] at h1
    obtain ⟨u, hu⟩ := strip (show a ∣ b * H e f g h from ⟨_, h1⟩)
    obtain ⟨v, hv⟩ := strip (show a ∣ b * H e f e f from ⟨_, h0⟩)
    have hav : a ∣ b * v := by
      refine ⟨u, mul_left_cancel₀ ha.ne_zero ?_⟩
      calc
        a * (b * v) = b * (a * v) := by ring
        _ = a * (a * u) := by simpa only [hu, hv] using h0
    obtain ⟨w, hw⟩ := strip hav
    change a ^ 2 ∣ H e f e f
    exact ⟨w, by rw [hv, hw]; ring⟩
  obtain ⟨u, hu⟩ := square_dvd p (constant_factor (mul_ne_zero hb hk) hp)
  obtain ⟨v, hv⟩ := square_dvd q (constant_factor (mul_ne_zero ha.ne_zero hk) hq)
  have hL : J (C a * p + C b * q) = a * J p + b * J q := by
    simp only [J, dadd, dscale, map_add, map_mul, eval_C]
  have hR : J (T + C r * T ^ 2) = 2 * r * a ^ 2 := by
    simp only [J, dadd, dscale, dsq, dmul, dt₁, dC, zero_mul, mul_zero,
      zero_add, add_zero, map_mul, map_add, eval_C]
    ring
  refine ⟨u, v, mul_left_cancel₀ (pow_ne_zero 2 ha.ne_zero) ?_⟩
  calc
    a ^ 2 * (2 * r) = J (T + C r * T ^ 2) := by rw [hR]; ring
    _ = a * J p + b * J q := by rw [← hF, hL]
    _ = a ^ 2 * (a * u + b * v) := by rw [hu, hv]; ring

noncomputable def relation (a b r : R) : MvPolynomial (Fin 3) R :=
  C a * X 1 + C b * X 2 - (X 0 + C r * X 0 ^ 2)

private theorem slopes_cover {a b r c l m : R} (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hs : Function.Surjective (aeval ![T,p,q] :
      MvPolynomial (Fin 3) R →ₐ[R] Plane R))
    (hk : ∀ z : MvPolynomial (Fin 3) R, aeval ![T,p,q] z = 0 → relation a b r ∣ z) :
    (∃ e f : R, a = l * e + m * f) ∧ (∃ g h : R, b = l * g + m * h) := by
  classical
  let E : MvPolynomial (Fin 3) R →ₐ[R] Plane R := aeval ![T,p,q]
  change Function.Surjective E at hs
  obtain ⟨G, hG⟩ := hs (X 0)
  obtain ⟨H, hH⟩ := hs (X 1)
  let L : MvPolynomial (Fin 3) R := X 0 - (C c + (C l * G + C m * H))
  have hc (z : R) : E (C z) = C z := E.commutes z
  have hy : E (X 0) = T := aeval_X _ _
  have hL : E L = 0 := by
    simp only [L, map_sub, map_add, map_mul, hc, hy, hG, hH, hT, sub_self]
  obtain ⟨K, hK⟩ := hk L hL
  let pt : Fin 3 → R := ![c, eval (0 : Fin 2 → R) p, eval (0 : Fin 2 → R) q]
  have hpt : eval pt (relation a b r) = 0 := by
    have ht : eval (0 : Fin 2 → R) T = c := by simp [hT]
    have he := congrArg (eval (0 : Fin 2 → R)) hF
    simp only [map_add, map_mul, map_pow, eval_C, ht] at he
    simpa [relation, pt, sub_eq_zero] using he
  let J (i : Fin 3) (z : MvPolynomial (Fin 3) R) := eval pt (pderiv i z)
  have prod (i : Fin 3) (z w : MvPolynomial (Fin 3) R) :
      J i (z * w) = J i z * eval pt w + eval pt z * J i w := by
    simp only [J, Derivation.leibniz, smul_eq_mul, map_add, map_mul] <;> ring
  have eqn (i : Fin 3) :
      J i (X 0) - (l * J i G + m * J i H) = J i (relation a b r) * eval pt K := by
    have he := congrArg (J i) hK
    rw [prod, hpt, zero_mul, add_zero] at he
    simpa only [J, L, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul, eval_C] using he
  let w := 1 + 2 * r * c
  have j₀ : J 0 (relation a b r) = -w := by
    simp [J, relation, pt, w, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have j₁ : J 1 (relation a b r) = a := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have j₂ : J 2 (relation a b r) = b := by
    simp [J, relation, pt, pow_two, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] <;> ring
  have e₀ := eqn 0
  have e₁ := eqn 1
  have e₂ := eqn 2
  rw [j₀, show J 0 (X 0) = 1 by simp [J, pderiv_X]] at e₀
  rw [j₁, show J 1 (X 0) = 0 by simp [J, pderiv_X]] at e₁
  rw [j₂, show J 2 (X 0) = 0 by simp [J, pderiv_X]] at e₂
  constructor
  · refine ⟨a * J 0 G + w * J 1 G, a * J 0 H + w * J 1 H, ?_⟩
    linear_combination a * e₀ + w * e₁
  · refine ⟨b * J 0 G + w * J 2 G, b * J 0 H + w * J 2 H, ?_⟩
    linear_combination b * e₀ + w * e₂

private theorem mapped_obstruction {S : Type} [CommRing S] [IsDomain S]
    (φ : R →+* S) {a b r c l m : R}
    (ha : Prime (φ a)) (hab : ¬ φ a ∣ φ b) (T p q : Plane R)
    (hT : T = C c + (C l * X 0 + C m * X 1))
    (hF : C a * p + C b * q = T + C r * T ^ 2)
    (hs : Function.Surjective (aeval ![T,p,q] :
      MvPolynomial (Fin 3) R →ₐ[R] Plane R))
    (hk : ∀ z : MvPolynomial (Fin 3) R, aeval ![T,p,q] z = 0 → relation a b r ∣ z) :
    ∃ u v : S, 2 * φ r = φ a * u + φ b * v := by
  classical
  obtain ⟨⟨e, f, he⟩, ⟨g, h, hh⟩⟩ := slopes_cover T p q hT hF hs hk
  have hy (i : Fin 3) :
      map φ ((![T,p,q] : Fin 3 → Plane R) i) =
        (![map φ T, map φ p, map φ q] : Fin 3 → Plane S) i := by
    fin_cases i <;> rfl
  have comp (z : MvPolynomial (Fin 3) R) :
      map φ (aeval ![T,p,q] z) =
        aeval ![map φ T, map φ p, map φ q] (map φ z) := by
    induction z using MvPolynomial.induction_on with
    | C d =>
      have h₁ : aeval ![T,p,q] (C d) = C d := (aeval _).commutes d
      have h₂ : aeval ![map φ T, map φ p, map φ q] (C (φ d)) = C (φ d) :=
        (aeval _).commutes _
      simp only [h₁, map_C, h₂]
    | add u v hu hv => simp only [map_add, hu, hv]
    | mul_X u i hu => simp only [map_mul, map_X, aeval_X, hu, hy]
  apply affine_obstruction (c := φ c) (l := φ l) (m := φ m) ha hab
    (map φ T) (map φ p) (map φ q)
  · simpa only [map_add, map_mul, map_C, map_X] using congrArg (map φ) hT
  · simpa only [map_add, map_mul, map_pow, map_C] using congrArg (map φ) hF
  · intro i
    obtain ⟨G, hG⟩ := hs (X i)
    refine ⟨map φ G, ?_⟩
    calc
      _ = map φ (aeval ![T,p,q] G) := (comp G).symm
      _ = map φ (X i : Plane R) := congrArg (map φ) hG
      _ = X i := by rw [map_X]
  · exact ⟨φ e, φ f, by simpa only [map_add, map_mul] using congrArg φ he⟩
  · exact ⟨φ g, φ h, by simpa only [map_add, map_mul] using congrArg φ hh⟩

end

local notation "B₄" => MvPolynomial (Fin 4) ℂ
local notation "a₄" => (X 0 * X 2 - X 1 ^ 2 : B₄)
local notation "b₄" => (X 0 * X 3 ^ 2 - 2 * X 1 * X 2 * X 3 + X 2 ^ 3 : B₄)
local notation "r₄" => (X 0 * X 3 - X 1 * X 2 : B₄)

/-- No polynomial plane chart over the four base variables makes `T` affine
in its two parameters, even with arbitrary coefficients in the base ring. -/
theorem sixfold_no_affine_parameter_chart :
    ¬ ∃ (T p q : MvPolynomial (Fin 2) B₄) (c l m : B₄),
      T = C c + (C l * X 0 + C m * X 1) ∧
      C a₄ * p + C b₄ * q = T + C r₄ * T ^ 2 ∧
      Function.Surjective (aeval ![T,p,q] :
        MvPolynomial (Fin 3) B₄ →ₐ[B₄] MvPolynomial (Fin 2) B₄) ∧
      ∀ z : MvPolynomial (Fin 3) B₄, aeval ![T,p,q] z = 0 → relation a₄ b₄ r₄ ∣ z := by
  classical
  rintro ⟨T, p, q, c, l, m, hT, hF, hs, hk⟩
  let R := Polynomial (Polynomial ℂ)
  let s : R := Polynomial.X
  let t : R := Polynomial.C (Polynomial.X : Polynomial ℂ)
  let b : R := t ^ 2 + s ^ 3
  let θ := (aeval (![1, 0, s, t] : Fin 4 → R) : B₄ →ₐ[ℂ] R).toRingHom
  have haθ : θ a₄ = s := by simp [θ]
  have hbθ : θ b₄ = b := by simp [θ, b]
  have hrθ : θ r₄ = t := by simp [θ]
  let π : R →+* Polynomial ℂ := Polynomial.constantCoeff
  have πs : π s = 0 := Polynomial.coeff_X_zero
  have πt : π t = Polynomial.X := Polynomial.coeff_C_zero
  have πb : π b = Polynomial.X ^ 2 := by
    change π (t ^ 2 + s ^ 3) = _
    rw [map_add, map_pow, map_pow, πt, πs] <;> simp
  have hprime : Prime (θ a₄) := by
    rw [haθ]
    change Prime (Polynomial.X : Polynomial (Polynomial ℂ))
    apply Polynomial.prime_X
  have hndvd : ¬ θ a₄ ∣ θ b₄ := by
    rw [haθ, hbθ]
    rintro ⟨g, hg⟩
    have hπ : π b = π s * π g := (congrArg π hg).trans (map_mul π s g)
    rw [πb, πs, zero_mul] at hπ
    exact (pow_ne_zero 2 (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)) hπ
  obtain ⟨u, v, he⟩ := mapped_obstruction θ (a := a₄) (b := b₄) (r := r₄)
    hprime hndvd T p q hT hF hs hk
  rw [haθ, hbθ, hrθ] at he
  have h : (2 : Polynomial ℂ) * Polynomial.X = Polynomial.X ^ 2 * π v := by
    calc
      _ = π (2 * t) := by rw [map_mul, map_ofNat, πt]
      _ = π (s * u + b * v) := congrArg π he
      _ = _ := by rw [map_add, map_mul, map_mul, πs, πb, zero_mul, zero_add]
  have h' : (2 : Polynomial ℂ) = Polynomial.X * π v := by
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    linear_combination h
  let ε : Polynomial ℂ →+* ℂ := Polynomial.constantCoeff
  have εX : ε Polynomial.X = 0 := Polynomial.coeff_X_zero
  have hz : (2 : ℂ) = 0 := by
    calc
      _ = ε 2 := by rw [map_ofNat]
      _ = ε (Polynomial.X * π v) := congrArg ε h'
      _ = 0 := by rw [map_mul, εX, zero_mul]
  norm_num at hz

end SixfoldAffine



end Problem
