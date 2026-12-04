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

namespace CylinderGraph

open Polynomial

private theorem reduce_den {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (x : R) (hx : f x ≠ 0) (u : S)
    (i : ℕ) (r : R) (hr : f r = f x ^ i * u) :
    ∃ (j : ℕ) (s : R), f s = f x ^ j * u ∧ (j = 0 ∨ ¬ x ∣ s) := by
  induction i generalizing r with
  | zero => exact ⟨0, r, hr, Or.inl rfl⟩
  | succ i ih =>
    by_cases h : x ∣ r
    · obtain ⟨t, rfl⟩ := h
      apply ih t
      apply mul_left_cancel₀ hx
      calc
        f x * f t = f (x * t) := (map_mul f _ _).symm
        _ = f x ^ (i + 1) * u := hr
        _ = f x * (f x ^ i * u) := by rw [pow_succ]; ring
    · exact ⟨i + 1, r, hr, Or.inr h⟩

private theorem chart_irred {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hinj : Function.Injective f) (x : R) (hx : Prime x)
    (hclear : ∀ u : S, ∃ (i : ℕ) (r : R), f r = f x ^ i * u) :
    IsUnit (f x) ∨ Irreducible (f x) := by
  by_cases hunit : IsUnit (f x)
  · exact Or.inl hunit
  have hfx : f x ≠ 0 := fun h => hx.ne_zero (hinj (h.trans (map_zero f).symm))
  have push {r : R} {i : ℕ} {u : S} (hr : f r = f x ^ i * u)
      (hi : i = 0 ∨ ¬ x ∣ r) (hd : x ∣ r) : f x ∣ u := by
    obtain rfl := hi.resolve_right (fun hn => hn hd)
    have he : f r = u := by simpa using hr
    obtain ⟨t, ht⟩ := hd
    exact ⟨f t, by rw [← he, ht, map_mul]⟩
  have cancel {a b : S} (hab : f x = a * b) (ha : f x ∣ a) : IsUnit b := by
    obtain ⟨t, ht⟩ := ha
    have he : f x * 1 = f x * (b * t) := by
      calc
        _ = a * b := by simpa only [mul_one] using hab
        _ = _ := by rw [ht]; ring
    exact isUnit_iff_dvd_one.mpr ⟨t, mul_left_cancel₀ hfx he⟩
  right
  refine ⟨hunit, ?_⟩
  intro u v huv
  obtain ⟨i₀, r₀, hr₀⟩ := hclear u
  obtain ⟨j₀, s₀, hs₀⟩ := hclear v
  obtain ⟨i, r, hr, hi⟩ := reduce_den f x hfx u i₀ r₀ hr₀
  obtain ⟨j, s, hs, hj⟩ := reduce_den f x hfx v j₀ s₀ hs₀
  have hrs : x ∣ r * s := by
    refine ⟨x ^ i * x ^ j, hinj ?_⟩
    calc
      f (r * s) = (u * v) * (f x ^ i * f x ^ j) := by rw [map_mul, hr, hs]; ring
      _ = f (x * (x ^ i * x ^ j)) := by rw [← huv]; simp only [map_mul, map_pow]
  rcases hx.dvd_or_dvd hrs with h | h
  · exact Or.inr (cancel huv (push hr hi h))
  · exact Or.inl (cancel (huv.trans (mul_comm _ _)) (push hs hj h))

private theorem irred_const {S : Type*} [CommRing S] [IsDomain S]
    {u : S} (hu : Irreducible u) : Irreducible (Polynomial.C u) := by
  let ε : Polynomial S →+* S := Polynomial.constantCoeff
  have hε (s : S) : ε (Polynomial.C s) = s := Polynomial.coeff_C_zero
  refine ⟨fun h => hu.not_isUnit ?_, ?_⟩
  · simpa only [hε] using h.map ε
  · intro p q hpq
    have hn : (Polynomial.C u : Polynomial S) ≠ 0 := by simpa using hu.ne_zero
    have hp : p ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hpq)
    have hq : q ≠ 0 := by
      intro hz
      exact hn (by simpa [hz] using hpq)
    have hd := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq] at hd
    have ep : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have eq' : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hab : u = p.coeff 0 * q.coeff 0 := by
      apply Polynomial.C_injective
      rw [map_mul, ← ep, ← eq']
      exact hpq
    have hor : IsUnit (p.coeff 0) ∨ IsUnit (q.coeff 0) := by
      apply hu.isUnit_or_isUnit
      exact hab
    rw [ep, eq']
    exact hor.imp (fun h => h.map Polynomial.C) (fun h => h.map Polynomial.C)

private theorem primitive_center
    {R A : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid (Polynomial R)]
    [CommRing A] (e : Polynomial A ≃+* Polynomial R)
    (x F : R) (d : ℕ) (hx : Prime x)
    (hs : e Polynomial.X = Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F) :
    (¬ x ∣ F) ∧
      ((Ideal.span {x, F} : Ideal R) = ⊤ ∨ (Ideal.span {x, F} : Ideal R).IsPrime) := by
  classical
  let ι : A →+* Polynomial R := e.toRingHom.comp Polynomial.C
  have hι : Function.Injective ι := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := Function.Injective.isDomain ι hι
  let π : Polynomial R →+* A := Polynomial.constantCoeff.comp e.symm.toRingHom
  let f : R →+* A := π.comp Polynomial.C
  have hπι (a : A) : π (ι a) = a := by
    change (e.symm (e (Polynomial.C a))).coeff 0 = a
    rw [e.symm_apply_apply, Polynomial.coeff_C_zero]
  have hπ : Function.Surjective π := fun a => ⟨ι a, hπι a⟩
  have hπX : π (e Polynomial.X) = 0 := by
    change (e.symm (e Polynomial.X)).coeff 0 = 0
    rw [e.symm_apply_apply, Polynomial.coeff_X_zero]
  have hk (p : Polynomial R) :
      π p = 0 ↔ (Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F) ∣ p := by
    rw [← hs]
    constructor
    · intro hz
      change (e.symm p).coeff 0 = 0 at hz
      have ht := Polynomial.X_dvd_sub_C (p := e.symm p)
      rw [hz, map_zero, sub_zero] at ht
      obtain ⟨q, hq⟩ := ht
      exact ⟨e q, by simpa using congrArg e hq⟩
    · rintro ⟨q, hq⟩
      rw [hq, map_mul, hπX, zero_mul]
  have hlin : (Polynomial.C (x ^ (d + 1)) * Polynomial.X : Polynomial R).natDegree = 1 := by
    rw [Polynomial.natDegree_mul (show Polynomial.C (x ^ (d + 1)) ≠ 0 by
      simpa using pow_ne_zero (d + 1) hx.ne_zero) Polynomial.X_ne_zero]
    simp
  have hdeg : (Polynomial.C (x ^ (d + 1)) * Polynomial.X + Polynomial.C F).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (show (Polynomial.C F).natDegree < (Polynomial.C (x ^ (d + 1)) * Polynomial.X).natDegree by
        simpa only [Polynomial.natDegree_C, hlin] using Nat.zero_lt_one), hlin]
  have hf0 (r : R) (hr : f r = 0) : r = 0 := by
    by_contra hn
    have hle := Polynomial.natDegree_le_of_dvd ((hk (Polynomial.C r)).mp hr)
      (show (Polynomial.C r : Polynomial R) ≠ 0 by simpa using hn)
    rw [hdeg, Polynomial.natDegree_C] at hle
    omega
  have hinj : Function.Injective f := by
    intro r t he
    apply sub_eq_zero.mp
    apply hf0
    rw [map_sub, he, sub_self]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    let T : Polynomial R := Polynomial.C (x ^ d) * Polynomial.X + Polynomial.C z
    have H : e Polynomial.X = Polynomial.C x * T := by
      rw [hs, hz]
      simp only [T, pow_succ, map_mul]
      ring
    have hfx : f x ≠ 0 := fun h => hx.ne_zero (hf0 _ h)
    have h := hπX
    rw [H, map_mul] at h
    obtain ⟨q, hq⟩ := (hk T).mp ((mul_eq_zero.mp h).resolve_left hfx)
    rw [← hs, H] at hq
    have hn : T ≠ 0 := by
      intro hz'
      rw [hz', mul_zero] at H
      exact Polynomial.X_ne_zero (e.injective (H.trans (map_zero e).symm))
    have he : T * 1 = T * (Polynomial.C x * q) := by
      calc
        T * 1 = T := mul_one _
        _ = Polynomial.C x * T * q := hq
        _ = _ := by ring
    have hv := congrArg (Polynomial.eval (0 : R)) (mul_left_cancel₀ hn he)
    have hu : IsUnit x := isUnit_iff_dvd_one.mpr ⟨q.eval 0, by simpa using hv⟩
    exact hx.2.1 hu
  have hrel : f (-F) = f x ^ (d + 1) * π Polynomial.X := by
    have he := (hk _).mpr (dvd_refl _)
    rw [map_add, map_mul] at he
    change f (x ^ (d + 1)) * π Polynomial.X + f F = 0 at he
    rw [map_pow] at he
    rw [map_neg]
    linear_combination -he
  have hclear (a : A) : ∃ (i : ℕ) (r : R), f r = f x ^ i * a := by
    obtain ⟨p, rfl⟩ := hπ a
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨i, r, hr⟩ := hp
      obtain ⟨j, t, ht⟩ := hq
      refine ⟨i + j, x ^ j * r + x ^ i * t, ?_⟩
      calc
        _ = f x ^ j * (f x ^ i * π p) + f x ^ i * (f x ^ j * π q) := by
          simp only [map_add, map_mul, map_pow, hr, ht]
        _ = _ := by rw [pow_add, map_add]; ring
    | monomial k r =>
      refine ⟨(d + 1) * k, r * (-F) ^ k, ?_⟩
      calc
        _ = f r * (f x ^ (d + 1) * π Polynomial.X) ^ k := by rw [map_mul, map_pow, hrel]
        _ = _ := by
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, pow_mul]
          change f r * ((f x ^ (d + 1)) ^ k * π Polynomial.X ^ k) =
            (f x ^ (d + 1)) ^ k * (f r * π Polynomial.X ^ k)
          ring
  let I : Ideal R := Ideal.span {x, F}
  change I = ⊤ ∨ I.IsPrime
  have hxI : x ∈ I := Ideal.subset_span (by simp)
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hdivF : f x ∣ f F := by
    refine ⟨-(f x ^ d * π Polynomial.X), ?_⟩
    rw [map_neg, pow_succ] at hrel
    linear_combination -hrel
  have hle : I ≤ Ideal.comap f (Ideal.span {f x}) := by
    apply Ideal.span_le.mpr
    intro r hr
    change f r ∈ Ideal.span {f x}
    apply Ideal.mem_span_singleton.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact dvd_refl _
    · exact hdivF
  have hmem (r : R) : r ∈ I ↔ f x ∣ f r := by
    constructor
    · exact fun h => Ideal.mem_span_singleton.mp (hle h)
    · rintro ⟨a, ha⟩
      obtain ⟨p, rfl⟩ := hπ a
      have ht : π (Polynomial.C r - Polynomial.C x * p) = 0 := by
        rw [map_sub, map_mul]
        exact sub_eq_zero.mpr ha
      obtain ⟨q, hq⟩ := (hk _).mp ht
      have he := congrArg (Polynomial.eval (0 : R)) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, mul_zero, zero_add] at he
      have hh : r = p.eval 0 * x + q.eval 0 * F := by linear_combination he
      rw [hh]
      exact I.add_mem (I.mul_mem_left _ hxI) (I.mul_mem_left _ hFI)
  by_cases htop : I = ⊤
  · exact Or.inl htop
  right
  refine ⟨htop, ?_⟩
  intro a b hab
  have hd := (hmem _).mp hab
  rw [map_mul] at hd
  rcases chart_irred f hinj x hx hclear with hu | hi
  · exact Or.inl ((hmem _).mpr ((isUnit_iff_dvd_one.mp hu).trans (one_dvd _)))
  · have hC := irred_const hi
    have heC : Irreducible (e (Polynomial.C (f x))) :=
      (MulEquiv.irreducible_iff e).mpr hC
    have hpι : Prime (ι (f x)) := heC.prime
    have hιd : ι (f x) ∣ ι (f a) * ι (f b) := by
      rw [← map_mul]
      exact map_dvd ι hd
    have back {s t : A} (h : ι s ∣ ι t) : s ∣ t := by
      simpa only [hπι] using map_dvd π h
    exact (hpι.dvd_or_dvd hιd).imp
      (fun h => (hmem _).mpr (back h)) (fun h => (hmem _).mpr (back h))

/-- For a cylinder slice `a^(d+1) Y + F(Z)`, a single root of `F` over
`B/(a)` forces the scheme-theoretic graph-center equality in `B[Z]`. -/
theorem graph_center_of_residual_root
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid (Polynomial (Polynomial B))]
    (e : Polynomial A ≃+* Polynomial (Polynomial B))
    (a u : B) (F : Polynomial B) (d : ℕ) (ha : Prime (Polynomial.C a))
    (hs : e Polynomial.X =
      Polynomial.C ((Polynomial.C a) ^ (d + 1)) * Polynomial.X + Polynomial.C F)
    (hroot : a ∣ F.eval u) :
    (Ideal.span {Polynomial.C a, F} : Ideal (Polynomial B)) =
      Ideal.span {Polynomial.C a, Polynomial.X - Polynomial.C u} := by
  classical
  let b : Polynomial B := Polynomial.C a
  let L : Polynomial B := Polynomial.X - Polynomial.C u
  let I : Ideal (Polynomial B) := Ideal.span {b, F}
  let J : Ideal (Polynomial B) := Ideal.span {b, L}
  change I = J
  obtain ⟨hn, hc⟩ := primitive_center e b F d ha hs
  obtain ⟨t, ht⟩ := hroot
  have hz : (F - Polynomial.C (F.eval u)).IsRoot u := by
    change (F - Polynomial.C (F.eval u)).eval u = 0
    simp
  have hd : L ∣ F - Polynomial.C (F.eval u) := by
    first | exact Polynomial.dvd_iff_isRoot.mpr hz | exact?
  obtain ⟨Q, hQ⟩ := hd
  have hshape : F = L * Q + b * Polynomial.C t := by
    rw [ht, map_mul] at hQ
    dsimp only [b]
    linear_combination hQ
  have hbI : b ∈ I := Ideal.subset_span (by simp)
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have hbJ : b ∈ J := Ideal.subset_span (by simp)
  have hLJ : L ∈ J := Ideal.subset_span (by simp)
  have hFJ : F ∈ J := by
    rw [hshape, mul_comm L Q, mul_comm b (Polynomial.C t)]
    exact J.add_mem (J.mul_mem_left _ hLJ) (J.mul_mem_left _ hbJ)
  have hLI : L ∈ I := by
    change I = ⊤ ∨ I.IsPrime at hc
    rcases hc with htop | hp
    · simp [htop]
    have hprod : L * Q ∈ I := by
      have he : L * Q = F - Polynomial.C t * b := by linear_combination -hshape
      rw [he]
      exact I.sub_mem hFI (I.mul_mem_left _ hbI)
    rcases hp.mem_or_mem hprod with hl | hq
    · exact hl
    have hcombo : ∃ r s : Polynomial B, Q = b * r + F * s := by
      first
      | obtain ⟨r, s, he⟩ := Ideal.mem_span_pair.mp hq
        exact ⟨r, s, by first | linear_combination he | linear_combination -he⟩
      | have hsup : I = Ideal.span {b} ⊔ Ideal.span {F} := by
          dsimp only [I]
          rw [← Ideal.span_union] <;> simp
        rw [hsup] at hq
        obtain ⟨r, hr, s, hs', he⟩ := Submodule.mem_sup.mp hq
        obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.mp hr
        obtain ⟨s', hs''⟩ := Ideal.mem_span_singleton.mp hs'
        exact ⟨r', s', by rw [← he, hr', hs'']⟩
    obtain ⟨r, s, hrs⟩ := hcombo
    have hnotQ : ¬ b ∣ Q := by
      rintro ⟨k, hk⟩
      apply hn
      exact ⟨L * k + Polynomial.C t, by rw [hshape, hk]; ring⟩
    have hdiv : b ∣ Q * (1 - L * s) := by
      refine ⟨r + Polynomial.C t * s, ?_⟩
      linear_combination hrs + s * hshape
    obtain ⟨k, hk⟩ := (ha.dvd_or_dvd hdiv).resolve_left hnotQ
    have hev := congrArg (Polynomial.eval u) hk
    have hu : IsUnit a := isUnit_iff_dvd_one.mpr ⟨k.eval u, by simpa [L, b] using hev⟩
    exact False.elim (ha.2.1 (hu.map Polynomial.C))
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · exact hbJ
    · exact hFJ
  · apply Ideal.span_le.mpr
    intro z hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with rfl | rfl
    · exact hbI
    · exact hLI

end CylinderGraph



end Problem
