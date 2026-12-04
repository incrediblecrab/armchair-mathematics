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

namespace SixfoldOrbit

set_option maxHeartbeats 2000000

@[ext] structure Tail (R : Type*) where
  y : R
  z : R
  h : R
  u : R
  v : R
  t : R

abbrev Pt (R : Type*) := R × Tail R

private def Tail.map {R S : Type*} (p : Tail R) (g : R → S) : Tail S :=
  ⟨g p.y, g p.z, g p.h, g p.u, g p.v, g p.t⟩

variable {R : Type*} [CommRing R]

namespace Transverse

def a (p : Pt R) := p.1 * p.2.z - p.2.y ^ 2
def b (p : Pt R) := p.1 * p.2.h ^ 2 - 2 * p.2.y * p.2.z * p.2.h + p.2.z ^ 3
def r (p : Pt R) := p.1 * p.2.h - p.2.y * p.2.z
def F (p : Pt R) := a p * p.2.u + b p * p.2.v - p.2.t - r p * p.2.t ^ 2

private theorem syzygy (p : Pt R) : r p ^ 2 = p.1 * b p - p.2.z ^ 2 * a p := by
  unfold a b r
  ring

private def vt (A B D i j k s : R) (q : Tail R) : Tail R :=
  let T := q.t + s * (A * i + B * j)
  let S := 1 + D * (q.t + T)
  {q with t := T, u := q.u + s * (i * S + B * k), v := q.v + s * (j * S - A * k)}

def vertical (i j k s : R) (p : Pt R) : Pt R :=
  (p.1, vt (a p) (b p) (r p) i j k s p.2)

private theorem vt_add (A B D i j k s d : R) (q : Tail R) :
    vt A B D i j k d (vt A B D i j k s q) = vt A B D i j k (s + d) q := by
  apply Tail.ext <;> simp only [vt] <;> ring

private theorem vertical_add (i j k s d : R) (p : Pt R) :
    vertical i j k d (vertical i j k s p) = vertical i j k (s + d) p :=
  Prod.ext rfl (vt_add _ _ _ _ _ _ _ _ _)

private theorem vertical_zero (i j k : R) (p : Pt R) : vertical i j k 0 p = p := by
  apply Prod.ext
  · rfl
  · apply Tail.ext <;> simp [vertical, vt]

private theorem vertical_F (i j k s : R) (p : Pt R) :
    F (vertical i j k s p) = F p := by
  change a p * (vt (a p) (b p) (r p) i j k s p.2).u +
      b p * (vt (a p) (b p) (r p) i j k s p.2).v -
      (vt (a p) (b p) (r p) i j k s p.2).t -
      r p * (vt (a p) (b p) (r p) i j k s p.2).t ^ 2 = F p
  simp only [vt, F]
  ring

private def lead (q : Tail R) := q.z * q.u + q.h ^ 2 * q.v - q.h * q.t ^ 2
private def rest (q : Tail R) :=
  -(q.y ^ 2) * q.u + (-(2 * q.y * q.z * q.h) + q.z ^ 3) * q.v - q.t +
    q.y * q.z * q.t ^ 2

private theorem splitF (p : Pt R) : F p = p.1 * lead p.2 + rest p.2 := by
  unfold F a b r lead rest
  ring

private def rise (l s : R) (q : Tail R) := 2 * q.h * q.t + q.h * q.u * l * s

private def shift (l s : R) (q : Tail R) : Tail R :=
  {q with z := q.z + l * s * rise l s q, t := q.t + l * s * q.u}

private theorem lead_shift (l s : R) (q : Tail R) : lead (shift l s q) = lead q := by
  simp only [lead, shift, rise]
  ring

private theorem shift_add (l s d : R) (q : Tail R) :
    shift l d (shift l s q) = shift l (s + d) q := by
  apply Tail.ext <;> simp only [shift, rise] <;> ring

private def speed (l s : R) (q : Tail R) :=
  let Q := shift l s q
  q.u + (2 * q.y * q.h - (Q.z ^ 2 + Q.z * q.z + q.z ^ 2)) * rise l s q * q.v -
    q.y * (rise l s q * Q.t ^ 2 + q.z * q.u * (Q.t + q.t))

private theorem rest_shift (l s : R) (q : Tail R) :
    rest (shift l s q) + l * (s * speed l s q) = rest q := by
  simp only [rest, speed, shift, rise]
  ring

def horizontal (s : R) (p : Pt R) : Pt R :=
  (p.1 + s * speed (lead p.2) s p.2, shift (lead p.2) s p.2)

private theorem horizontal_F (s : R) (p : Pt R) : F (horizontal s p) = F p := by
  simp only [splitF, horizontal, lead_shift]
  linear_combination rest_shift (lead p.2) s p.2

private theorem horizontal_zero (p : Pt R) : horizontal 0 p = p := by
  apply Prod.ext
  · simp [horizontal]
  · apply Tail.ext <;> simp [horizontal, shift]

private theorem speed_add [IsDomain R] (l s d : R) (q : Tail R) :
    s * speed l s q + d * speed l d (shift l s q) = (s + d) * speed l (s + d) q := by
  by_cases hl : l = 0
  · subst l
    simp only [speed, shift, rise, zero_mul, mul_zero, add_zero]
    ring
  · apply mul_left_cancel₀ hl
    have h := rest_shift l d (shift l s q)
    rw [shift_add] at h
    linear_combination rest_shift l s q + h - rest_shift l (s + d) q

private theorem horizontal_add [IsDomain R] (s d : R) (p : Pt R) :
    horizontal d (horizontal s p) = horizontal (s + d) p := by
  apply Prod.ext
  · change (p.1 + s * speed (lead p.2) s p.2) +
        d * speed (lead (shift (lead p.2) s p.2)) d (shift (lead p.2) s p.2) =
      p.1 + (s + d) * speed (lead p.2) (s + d) p.2
    rw [lead_shift, add_assoc, speed_add]
  · change shift (lead (shift (lead p.2) s p.2)) d (shift (lead p.2) s p.2) =
      shift (lead p.2) (s + d) p.2
    rw [lead_shift, shift_add]

private def mark (p : Pt R) (s : R) : Pt R :=
  (p.1, {p.2 with u := s + r p * a p * s ^ 2, v := 0, t := a p * s})

private theorem solve_step (A B d du dv S : ℂ) (he : A * du + B * dv = d * S)
    (hz : A = 0 → B = 0 → d = 0 ∧ S = 1) :
    ∃ i j k : ℂ, A * i + B * j = d ∧ i * S + B * k = du ∧ j * S - A * k = dv := by
  by_cases hA : A = 0
  · subst A
    by_cases hB : B = 0
    · obtain ⟨hd, hS⟩ := hz rfl hB
      exact ⟨du, dv, 0, by simp [hB, hd, hS]⟩
    · have hj : B * (d / B) = d := by rw [mul_comm, div_mul_cancel₀ _ hB]
      have hk : B * (du / B) = du := by rw [mul_comm, div_mul_cancel₀ _ hB]
      refine ⟨0, d / B, du / B, by simp [hj], by simp [hk], ?_⟩
      apply mul_left_cancel₀ hB
      linear_combination S * hj - he
  · have hi : A * (d / A) = d := by rw [mul_comm, div_mul_cancel₀ _ hA]
    have hk : A * (-dv / A) = -dv := by rw [mul_comm, div_mul_cancel₀ _ hA]
    refine ⟨d / A, 0, -dv / A, by simp [hi], ?_, by simp [hk]⟩
    apply mul_left_cancel₀ hA
    linear_combination S * hi + B * hk - he

private theorem reach_mark (p : Pt ℂ) (hp : F p = 0) (s : ℂ) :
    ∃ i j k : ℂ, vertical i j k 1 p = mark p s := by
  let q := mark p s
  have hq : a p * q.2.u + b p * q.2.v - q.2.t - r p * q.2.t ^ 2 = 0 := by
    dsimp only [q, mark]
    ring
  have he : a p * (q.2.u - p.2.u) + b p * (q.2.v - p.2.v) =
      (q.2.t - p.2.t) * (1 + r p * (p.2.t + q.2.t)) := by
    unfold F at hp
    linear_combination hq - hp
  obtain ⟨i, j, k, hd, hu, hv⟩ := solve_step _ _ _ _ _ _ he (by
    intro ha hb
    have hr : r p = 0 := by simpa [ha, hb] using syzygy p
    have ht : p.2.t = 0 := by simpa [F, ha, hb, hr] using hp
    exact ⟨by simp [q, mark, ha, ht], by simp [hr]⟩)
  have hT : p.2.t + (a p * i + b p * j) = q.2.t := by rw [hd]; ring
  refine ⟨i, j, k, Prod.ext rfl ?_⟩
  change (vt (a p) (b p) (r p) i j k 1 p.2) = q.2
  apply Tail.ext
  · rfl
  · rfl
  · rfl
  · simp only [vt, one_mul, hT]
    linear_combination hu
  · simp only [vt, one_mul, hT]
    linear_combination hv
  · simpa only [vt, one_mul] using hT

private theorem transverse_mark (p : Pt ℂ) :
    ∃ s : ℂ, speed (lead (mark p s).2) 0 (mark p s).2 ≠ 0 := by
  by_contra! h
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  simp only [speed, shift, rise, mark, mul_zero, zero_mul, add_zero] at h₁ h₂ h₃
  have bad : (6 : ℂ) = 0 := by linear_combination 6 * h₁ - 2 * h₂ - h₃
  norm_num at bad

def flow (i j k s : R) (p : Pt R) : Pt R :=
  vertical i j k (-1) (horizontal s (vertical i j k 1 p))

theorem flow_zero (i j k : ℂ) (p : Pt ℂ) : flow i j k 0 p = p := by
  simp only [flow, horizontal_zero, vertical_add, add_neg_cancel, vertical_zero]

theorem flow_add (i j k s d : ℂ) (p : Pt ℂ) :
    flow i j k d (flow i j k s p) = flow i j k (s + d) p := by
  simp only [flow, vertical_add, neg_add_cancel, vertical_zero, horizontal_add]

theorem flow_F (i j k s : ℂ) (p : Pt ℂ) : F (flow i j k s p) = F p := by
  simp only [flow, vertical_F, horizontal_F]

private noncomputable def slopePoly (q : Tail ℂ) : Polynomial ℂ :=
  speed (Polynomial.C (lead q)) Polynomial.X
    ⟨Polynomial.C q.y, Polynomial.C q.z, Polynomial.C q.h,
     Polynomial.C q.u, Polynomial.C q.v, Polynomial.C q.t⟩

private theorem slopePoly_eval (q : Tail ℂ) (s : ℂ) :
    (slopePoly q).eval s = speed (lead q) s q := by
  simp [slopePoly, speed, shift, rise]

theorem hits_every_x (p : Pt ℂ) (hp : F p = 0) :
    ∃ i j k : ℂ, ∀ c : ℂ, ∃ s : ℂ,
      (flow i j k s p).1 = c ∧ F (flow i j k s p) = 0 := by
  obtain ⟨t, ht⟩ := transverse_mark p
  obtain ⟨i, j, k, hijk⟩ := reach_mark p hp t
  let g := slopePoly (vertical i j k 1 p).2
  have hg : g.eval 0 ≠ 0 := by
    dsimp only [g]
    rw [slopePoly_eval, hijk]
    exact ht
  have hx (s : ℂ) : (flow i j k s p).1 = p.1 + s * g.eval s := by
    dsimp only [g]
    rw [slopePoly_eval]
    rfl
  have hg' : g ≠ 0 := by
    intro hz
    exact hg (by simp [hz])
  refine ⟨i, j, k, fun c => ?_⟩
  let f := Polynomial.X * g + Polynomial.C (p.1 - c)
  have hpos : 0 < (Polynomial.X * g).natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg', Polynomial.natDegree_X]
    omega
  have hd : f.natDegree = (Polynomial.X * g).natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hpos)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root f (by
    intro he
    have hz : f.natDegree = 0 := by simp [Polynomial.natDegree, he]
    omega)
  change (Polynomial.X * g + Polynomial.C (p.1 - c)).eval s = 0 at hs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hs
  refine ⟨s, ?_, (flow_F i j k s p).trans hp⟩
  rw [hx s]
  linear_combination hs

end Transverse

namespace Fiber

@[ext] structure Chart (R : Type*) where
  y : R
  a : R
  r : R
  w : R
  q : R
  f : R

private def Chart.map {S B : Type*} (v : Chart S) (g : S → B) : Chart B :=
  ⟨g v.y, g v.a, g v.r, g v.w, g v.q, g v.f⟩

private def tn {S : Type*} [Add S] [Sub S] [Mul S] (x r p q : S) :=
  x * p + r * (r * q - p * p)

private def vn {S : Type*} [Add S] [Sub S] [Mul S] (x r p q : S) :=
  x * x * q + (x * p + tn x r p q) * (r * q - p * p)

private def decode {S : Type*} [Add S] [Sub S] [Mul S] (x : S) (c : Chart S) : Tail S :=
  let z := c.a + c.y * c.y
  let p := c.a * c.w - x * c.f
  let v := vn x c.r p c.q
  ⟨c.y, z, x * c.r + c.y * z, x * x * x * x * x * c.w - z * z * v,
    v, tn x c.r p c.q⟩

private theorem decode_map {S B : Type*} [Add S] [Sub S] [Mul S] [Add B] [Sub B] [Mul B]
    (g : S → B) (ha : ∀ a b, g (a + b) = g a + g b)
    (hs : ∀ a b, g (a - b) = g a - g b) (hm : ∀ a b, g (a * b) = g a * g b)
    (x : S) (c : Chart S) :
    (decode x c).map g = decode (g x) (c.map g) := by
  apply Tail.ext <;> simp only [decode, vn, tn, Tail.map, Chart.map, ha, hs, hm]

private def a (x : R) (p : Tail R) := x * p.z - p.y ^ 2
private def b (x : R) (p : Tail R) := x * p.h ^ 2 - 2 * p.y * p.z * p.h + p.z ^ 3
private def r (x : R) (p : Tail R) := x * p.h - p.y * p.z
private def w (x : R) (p : Tail R) := x * p.u + p.z ^ 2 * p.v

def F (x : R) (p : Tail R) := a x p * p.u + b x p * p.v - p.t - r x p * p.t ^ 2

private def pc (x r t v : R) := x * t + r * (x * t ^ 2 - r * v)
private def qc (x r t v : R) := x * v + (pc x r t v + x * t) * (x * t ^ 2 - r * v)

private theorem pc_id (x : R) (p : Tail R) :
    a x p * w x p - x * F x p = pc x (r x p) p.t p.v := by
  unfold F pc a b r w
  ring

private theorem unT (x r t v : R) :
    tn x r (pc x r t v) (qc x r t v) = x ^ 2 * t := by
  unfold tn qc pc
  ring

private theorem unV (x r t v : R) :
    vn x r (pc x r t v) (qc x r t v) = x ^ 3 * v := by
  unfold vn tn qc pc
  ring

private def encode (x : R) (p : Tail R) : Chart R :=
  ⟨p.y, a x p, r x p, w x p, qc x (r x p) p.t p.v, F x p⟩

private def scale (x : R) (p : Tail R) : Tail R :=
  ⟨p.y, x * p.z, x ^ 2 * p.h, x ^ 6 * p.u, x ^ 3 * p.v, x ^ 2 * p.t⟩

private theorem decode_encode (x : R) (p : Tail R) :
    decode x (encode x p) = scale x p := by
  have hz : a x p + p.y * p.y = x * p.z := by unfold a; ring
  apply Tail.ext <;>
    simp only [decode, encode, pc_id, unT, unV, hz, scale] <;>
    dsimp only [r, w] <;> ring

private theorem inverse_pair {x r p q t v : ℂ} (hx : x ≠ 0)
    (ht : x ^ 2 * t = tn x r p q) (hv : x ^ 3 * v = vn x r p q) :
    pc x r t v = p ∧ qc x r t v = q := by
  let E := r * q - p * p
  change x ^ 2 * t = x * p + r * E at ht
  change x ^ 3 * v = x * x * q + (x * p + (x * p + r * E)) * E at hv
  have hD : x * (x * t ^ 2 - r * v) = -E := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    calc
      _ = (x ^ 2 * t) ^ 2 - r * (x ^ 3 * v) := by ring
      _ = x ^ 2 * (-E) := by rw [ht, hv]; dsimp [E]; ring
  have hP : pc x r t v = p := by
    apply mul_left_cancel₀ hx
    unfold pc
    linear_combination ht + r * hD
  refine ⟨hP, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  unfold qc
  rw [hP]
  linear_combination hv + x * (p + x * t) * hD - E * ht

private theorem encode_of_scaled {x : ℂ} (hx : x ≠ 0) (p : Tail ℂ) (c : Chart ℂ)
    (H : scale x p = decode x c) : encode x p = c := by
  let P := c.a * c.w - x * c.f
  have hy : p.y = c.y := congrArg Tail.y H
  have hz : x * p.z = c.a + c.y * c.y := congrArg Tail.z H
  have hh : x ^ 2 * p.h = x * c.r + c.y * (c.a + c.y * c.y) := congrArg Tail.h H
  have ht : x ^ 2 * p.t = tn x c.r P c.q := congrArg Tail.t H
  have hv : x ^ 3 * p.v = vn x c.r P c.q := congrArg Tail.v H
  have hu : x ^ 6 * p.u = x * x * x * x * x * c.w -
      (c.a + c.y * c.y) * (c.a + c.y * c.y) * vn x c.r P c.q := congrArg Tail.u H
  have hA : a x p = c.a := by unfold a; rw [hz, hy]; ring
  have hR : r x p = c.r := by
    rw [← hz, ← hy] at hh
    apply mul_left_cancel₀ hx
    unfold r
    linear_combination hh
  have hW : w x p = c.w := by
    rw [← hz, ← hv] at hu
    apply mul_left_cancel₀ (pow_ne_zero 5 hx)
    unfold w
    linear_combination hu
  obtain ⟨hP, hQ⟩ := inverse_pair hx ht hv
  have hf : F x p = c.f := by
    have he := pc_id x p
    rw [hA, hW, hR, hP] at he
    dsimp only [P] at he
    apply mul_left_cancel₀ hx
    linear_combination -he
  refine Chart.ext hy hA hR hW ?_ hf
  change qc x (r x p) p.t p.v = c.q
  rw [hR, hQ]

private theorem encode_injective {x : ℂ} (hx : x ≠ 0) : Function.Injective (encode x) := by
  intro p q he
  have H := (decode_encode x p).symm.trans ((congrArg (decode x) he).trans (decode_encode x q))
  have hy := congrArg (fun v : Tail ℂ => v.y) H
  have hz := congrArg (fun v : Tail ℂ => v.z) H
  have hh := congrArg (fun v : Tail ℂ => v.h) H
  have hu := congrArg (fun v : Tail ℂ => v.u) H
  have hv := congrArg (fun v : Tail ℂ => v.v) H
  have ht := congrArg (fun v : Tail ℂ => v.t) H
  exact Tail.ext hy (mul_left_cancel₀ hx hz) (mul_left_cancel₀ (pow_ne_zero 2 hx) hh)
    (mul_left_cancel₀ (pow_ne_zero 6 hx) hu) (mul_left_cancel₀ (pow_ne_zero 3 hx) hv)
    (mul_left_cancel₀ (pow_ne_zero 2 hx) ht)

private structure Jet {S : Type*} (d : S) where
  base : S
  vel : S

private instance {d : R} : Add (Jet d) :=
  ⟨fun u v => ⟨u.base + v.base, u.vel + v.vel⟩⟩
private instance {d : R} : Sub (Jet d) :=
  ⟨fun u v => ⟨u.base - v.base, u.vel - v.vel⟩⟩
private instance {d : R} : Mul (Jet d) :=
  ⟨fun u v => ⟨u.base * v.base, u.base * v.vel + u.vel * v.base + d * u.vel * v.vel⟩⟩

private def terminal {d : R} (u : Jet d) := u.base + d * u.vel

private theorem terminal_add {d : R} (u v : Jet d) :
    terminal (u + v) = terminal u + terminal v := by
  change u.base + v.base + d * (u.vel + v.vel) = _
  unfold terminal
  ring

private theorem terminal_sub {d : R} (u v : Jet d) :
    terminal (u - v) = terminal u - terminal v := by
  change u.base - v.base + d * (u.vel - v.vel) = _
  unfold terminal
  ring

private theorem terminal_mul {d : R} (u v : Jet d) :
    terminal (u * v) = terminal u * terminal v := by
  change u.base * v.base + d * (u.base * v.vel + u.vel * v.base + d * u.vel * v.vel) = _
  unfold terminal
  ring

private def step (c k : Chart R) (s : R) : Chart R :=
  ⟨c.y + s * k.y, c.a + s * k.a, c.r + s * k.r,
    c.w + s * k.w, c.q + s * k.q, c.f⟩

private def seed (x : R) (c k : Chart R) (s : R) : Chart (Jet (x ^ 7)) :=
  ⟨⟨c.y, s * k.y⟩, ⟨c.a, s * k.a⟩, ⟨c.r, s * k.r⟩,
    ⟨c.w, s * k.w⟩, ⟨c.q, s * k.q⟩, ⟨c.f, 0⟩⟩

private def traceJ (x : R) (k : Chart R) (s : R) (p : Tail R) : Tail (Jet (x ^ 7)) :=
  decode ⟨x, 0⟩ (seed x (encode x p) k s)

private theorem trace_start (x : R) (k : Chart R) (s : R) (p : Tail R) :
    (traceJ x k s p).map Jet.base = scale x p := by
  unfold traceJ
  rw [decode_map (Jet.base : Jet (x ^ 7) → R) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)]
  exact decode_encode x p

private theorem trace_end (x : R) (k : Chart R) (s : R) (p : Tail R) :
    (traceJ x k s p).map terminal = decode x (step (encode x p) k (x ^ 7 * s)) := by
  have H : (seed x (encode x p) k s).map terminal = step (encode x p) k (x ^ 7 * s) := by
    apply Chart.ext <;> simp only [seed, step, Chart.map, terminal] <;> ring
  unfold traceJ
  rw [decode_map (terminal : Jet (x ^ 7) → R) terminal_add terminal_sub terminal_mul, H]
  change decode (x + x ^ 7 * 0) _ = _
  rw [mul_zero, add_zero]

private def update (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7))) : Tail R :=
  ⟨p.y + x ^ 7 * j.y.vel, p.z + x ^ 6 * j.z.vel, p.h + x ^ 5 * j.h.vel,
    p.u + x * j.u.vel, p.v + x ^ 4 * j.v.vel, p.t + x ^ 5 * j.t.vel⟩

private def bump (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7))) : Tail R :=
  ⟨p.y + x ^ 7 * j.y.vel, p.z + x ^ 7 * j.z.vel, p.h + x ^ 7 * j.h.vel,
    p.u + x ^ 7 * j.u.vel, p.v + x ^ 7 * j.v.vel, p.t + x ^ 7 * j.t.vel⟩

private theorem scaled_update (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7)))
    (H : j.map Jet.base = scale x p) :
    scale x (update x p j) = j.map terminal := by
  calc
    _ = bump x (scale x p) j := by apply Tail.ext <;> dsimp only [scale, update, bump] <;> ring
    _ = _ := by rw [← H]; rfl

def act (k : Chart R) (s x : R) (p : Tail R) : Tail R :=
  update x p (traceJ x k s p)

@[simp] private theorem act_origin (k : Chart R) (s : R) (p : Tail R) :
    act k s 0 p = p := by
  apply Tail.ext <;> simp [act, update]

private theorem act_encoded {x : ℂ} (hx : x ≠ 0) (k : Chart ℂ) (s : ℂ) (p : Tail ℂ) :
    encode x (act k s x p) = step (encode x p) k (x ^ 7 * s) :=
  encode_of_scaled hx _ _ ((scaled_update x p _ (trace_start x k s p)).trans (trace_end x k s p))

theorem act_zero (k : Chart ℂ) (x : ℂ) (p : Tail ℂ) : act k 0 x p = p := by
  by_cases hx : x = 0
  · simp [hx]
  apply encode_injective hx
  rw [act_encoded hx]
  apply Chart.ext <;> simp [step]

theorem act_add (k : Chart ℂ) (s d x : ℂ) (p : Tail ℂ) :
    act k d x (act k s x p) = act k (s + d) x p := by
  by_cases hx : x = 0
  · simp [hx]
  apply encode_injective hx
  simp only [act_encoded hx]
  apply Chart.ext <;> simp only [step] <;> ring

private theorem encode_last (x : R) (p : Tail R) : (encode x p).f = F x p := rfl
private theorem step_last (c k : Chart R) (s : R) : (step c k s).f = c.f := rfl

theorem act_F (k : Chart ℂ) (s x : ℂ) (p : Tail ℂ) :
    F x (act k s x p) = F x p := by
  by_cases hx : x = 0
  · subst x
    rw [act_origin]
  have H := congrArg (fun c : Chart ℂ => c.f) (act_encoded hx k s p)
  simpa only [step_last, encode_last] using H

theorem sixfold_fiber_translations {x : ℂ} (hx : x ≠ 0) (p q : Tail ℂ)
    (hf : F x p = F x q) : ∃ k : Chart ℂ, act k 1 x p = q := by
  let A := encode x p
  let B := encode x q
  let k : Chart ℂ := ⟨(B.y - A.y) / x ^ 7, (B.a - A.a) / x ^ 7,
    (B.r - A.r) / x ^ 7, (B.w - A.w) / x ^ 7, (B.q - A.q) / x ^ 7, 0⟩
  have m (a b : ℂ) : a + (x ^ 7 * 1) * ((b - a) / x ^ 7) = b := by
    rw [mul_one, mul_comm (x ^ 7) ((b - a) / x ^ 7), div_mul_cancel₀ _ (pow_ne_zero 7 hx)]
    ring
  refine ⟨k, encode_injective hx ?_⟩
  rw [act_encoded hx]
  change step A k (x ^ 7 * 1) = B
  exact Chart.ext (m _ _) (m _ _) (m _ _) (m _ _) (m _ _) hf

end Fiber

def fiberFlow (k : Fiber.Chart R) (s : R) (p : Pt R) : Pt R :=
  (p.1, Fiber.act k s p.1 p.2)

theorem fiberFlow_zero (k : Fiber.Chart ℂ) (p : Pt ℂ) : fiberFlow k 0 p = p :=
  Prod.ext rfl (Fiber.act_zero k p.1 p.2)

theorem fiberFlow_add (k : Fiber.Chart ℂ) (s d : ℂ) (p : Pt ℂ) :
    fiberFlow k d (fiberFlow k s p) = fiberFlow k (s + d) p :=
  Prod.ext rfl (Fiber.act_add k s d p.1 p.2)

theorem fiberFlow_F (k : Fiber.Chart ℂ) (s : ℂ) (p : Pt ℂ) :
    Transverse.F (fiberFlow k s p) = Transverse.F p :=
  Fiber.act_F k s p.1 p.2

private theorem connect_at_one (p q : Pt ℂ) (hp : p.1 = 1) (hq : q.1 = 1)
    (hF : Transverse.F p = Transverse.F q) :
    ∃ k : Fiber.Chart ℂ, fiberFlow k 1 p = q := by
  have H : Fiber.F p.1 p.2 = Fiber.F q.1 q.2 := hF
  rw [hp, hq] at H
  obtain ⟨k, hk⟩ := Fiber.sixfold_fiber_translations one_ne_zero p.2 q.2 H
  refine ⟨k, Prod.ext (hp.trans hq.symm) ?_⟩
  change Fiber.act k 1 p.1 p.2 = q.2
  rw [hp]
  exact hk

theorem sixfold_three_flow_transitivity (p q : Pt ℂ)
    (hp : Transverse.F p = 0) (hq : Transverse.F q = 0) :
    ∃ (i j k i' j' k' s d : ℂ) (u : Fiber.Chart ℂ),
      Transverse.flow i' j' k' (-d) (fiberFlow u 1 (Transverse.flow i j k s p)) = q := by
  obtain ⟨i, j, k, h₁⟩ := Transverse.hits_every_x p hp
  obtain ⟨s, hs, hFs⟩ := h₁ 1
  obtain ⟨i', j', k', h₂⟩ := Transverse.hits_every_x q hq
  obtain ⟨d, hd, hFd⟩ := h₂ 1
  obtain ⟨u, hu⟩ := connect_at_one (Transverse.flow i j k s p)
    (Transverse.flow i' j' k' d q) hs hd (hFs.trans hFd.symm)
  refine ⟨i, j, k, i', j', k', s, d, u, ?_⟩
  calc
    _ = Transverse.flow i' j' k' (-d) (Transverse.flow i' j' k' d q) :=
      congrArg (Transverse.flow i' j' k' (-d)) hu
    _ = q := by rw [Transverse.flow_add, add_neg_cancel, Transverse.flow_zero]

end SixfoldOrbit



end Problem
