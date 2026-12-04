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

namespace OrbitLine

open Polynomial

private theorem prime_in_kernel_below
    {R T : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing T] [IsDomain T] (v : R →+* T) (t : R) :
    t ≠ 0 → v t = 0 → ∃ f : R, Prime f ∧ v f = 0 ∧ f ∣ t := by
  let P (a : R) := a ≠ 0 → v a = 0 → ∃ f : R, Prime f ∧ v f = 0 ∧ f ∣ a
  have unitCase (u : R) (hu : IsUnit u) : P u := by
    intro _ h
    have hh := hu.map v
    rw [h] at hh
    exact (not_isUnit_zero hh).elim
  have step (p a : R) (hp : Prime p) (ih : P a) : P (p * a) := by
    intro hn hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp, h, ⟨a, rfl⟩⟩
    · have ha : a ≠ 0 := by rintro rfl; simp at hn
      obtain ⟨f, hf, hv, b, hb⟩ := ih ha h
      exact ⟨f, hf, hv, ⟨p * b, by rw [hb]; ring⟩⟩
  change P t
  induction t using UniqueFactorizationMonoid.induction_on_prime
  · intro hn
    exact (hn rfl).elim
  · apply unitCase
    assumption
  · apply step <;> assumption

private theorem horizontal_kernel
    {D T : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid (Polynomial D)]
    [CommRing T] [IsDomain T] (v : Polynomial D →+* T)
    (hC : ∀ d : D, v (Polynomial.C d) = 0 → d = 0)
    (hn : ∃ t : Polynomial D, t ≠ 0 ∧ v t = 0) :
    ∃ f : Polynomial D, Prime f ∧ v f = 0 ∧ 0 < f.natDegree ∧
      ∀ t, v t = 0 → f ∣ t := by
  classical
  let Q (n : ℕ) := ∃ t : Polynomial D, t ≠ 0 ∧ v t = 0 ∧ t.natDegree = n
  have ex : ∃ n, Q n := by
    obtain ⟨t, ht, hv⟩ := hn
    exact ⟨_, t, ht, hv, rfl⟩
  obtain ⟨m, hm, hvm, hmdeg⟩ := Nat.find_spec ex
  obtain ⟨f, hf, hvf, hfm⟩ := prime_in_kernel_below v m hm hvm
  have hmin (t : Polynomial D) (ht : t ≠ 0) (hv : v t = 0) :
      f.natDegree ≤ t.natDegree := calc
    _ ≤ m.natDegree := natDegree_le_of_dvd hfm hm
    _ = Nat.find ex := hmdeg
    _ ≤ _ := Nat.find_min' ex (show Q t.natDegree from ⟨t, ht, hv, rfl⟩)
  have hpos : 0 < f.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_le_zero h
    have hc := hC (f.coeff 0) (he ▸ hvf)
    exact hf.ne_zero (he.trans (by simp [hc]))
  refine ⟨f, hf, hvf, hpos, ?_⟩
  intro t
  induction hd : t.natDegree using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro hv
    by_cases ht : t = 0
    · simp [ht]
    have le := hmin t ht hv
    have lf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
    have lt' : t.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ht
    let a := Polynomial.C f.leadingCoeff * t
    let b := Polynomial.monomial (t.natDegree - f.natDegree) t.leadingCoeff * f
    have hm' : Polynomial.monomial (t.natDegree - f.natDegree) t.leadingCoeff ≠ 0 := by
      simpa using lt'
    have da : a.natDegree = t.natDegree := by
      dsimp only [a]
      rw [natDegree_mul (Polynomial.C_ne_zero.mpr lf) ht, natDegree_C, zero_add]
    have db : b.natDegree = t.natDegree := by
      dsimp only [b]
      rw [natDegree_mul hm' hf.ne_zero]
      suffices (Polynomial.monomial (t.natDegree - f.natDegree) t.leadingCoeff).natDegree =
          t.natDegree - f.natDegree by omega
      simp [Polynomial.natDegree_monomial, lt']
    have lc : a.leadingCoeff = b.leadingCoeff := by
      simp [a, b, leadingCoeff_mul, mul_comm]
    have hsub : f ∣ a - b := by
      by_cases hz : a - b = 0
      · simp [hz]
      have hle := (natDegree_sub_le a b).trans (max_le da.le db.le)
      have hne : (a - b).natDegree ≠ t.natDegree := by
        intro he
        have hac : a.coeff t.natDegree = a.leadingCoeff := by rw [← da, coeff_natDegree]
        have hbc : b.coeff t.natDegree = b.leadingCoeff := by rw [← db, coeff_natDegree]
        have hc : (a - b).coeff t.natDegree = 0 := calc
          _ = a.coeff t.natDegree - b.coeff t.natDegree := by
            first | exact Polynomial.coeff_sub _ _ _ | apply Polynomial.coeff_sub | simp
          _ = 0 := by rw [hac, hbc, lc, sub_self]
        rw [← he, coeff_natDegree] at hc
        exact (leadingCoeff_ne_zero.mpr hz) hc
      apply ih (a-b).natDegree (by omega) (a-b) rfl
      simp [a, b, hv, hvf]
    have hb : f ∣ b := dvd_mul_left _ _
    have ha : f ∣ Polynomial.C f.leadingCoeff * t := by simpa [a] using dvd_add hsub hb
    rcases hf.dvd_or_dvd ha with h | h
    · obtain ⟨k, hk⟩ := h
      exact (lf (hC _ (by rw [hk, map_mul, hvf, zero_mul]))).elim
    · exact h

private theorem pointed_aeval_injective
    {B A : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra B A]
    (ρ : A →ₐ[B] B) (s : A) (hs : s ≠ 0) (hρ : ρ s = 0) :
    Function.Injective (Polynomial.aeval s : Polynomial B →ₐ[B] A) := by
  have ker (p : Polynomial B) : Polynomial.aeval s p = 0 → p = 0 := by
    induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      intro hp
      by_contra hn
      have h := Polynomial.aeval_algHom_apply ρ s p
      rw [hp, map_zero, hρ] at h
      have hc : p.coeff 0 = 0 := by simpa [Polynomial.aeval_def] using h
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
      have hqn : q ≠ 0 := by rintro rfl; simp [hq] at hn
      have hd' := congrArg Polynomial.natDegree hq
      rw [natDegree_mul Polynomial.X_ne_zero hqn, natDegree_X] at hd'
      rw [hq, map_mul, Polynomial.aeval_X] at hp
      exact hqn (ih q.natDegree (by omega) q rfl ((mul_eq_zero.mp hp).resolve_left hs))
  intro p q h
  exact sub_eq_zero.mp (ker (p-q) (by rw [map_sub, h, sub_self]))

theorem cancellation_of_horizontal_section
    {B A D : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra B A]
    [CommRing D] [IsDomain D] [Algebra B D] [UniqueFactorizationMonoid (Polynomial D)]
    (e : Polynomial A ≃ₐ[B] Polynomial D) (ρ : A →ₐ[B] B)
    (horiz : ∀ d : D, (e.symm (Polynomial.C d)).map ρ.toRingHom = 0 → d = 0)
    (hn : ∃ a : A, a ≠ algebraMap B A (ρ a)) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  classical
  let v : Polynomial D →+* Polynomial B :=
    (Polynomial.mapRingHom ρ.toRingHom).comp e.symm.toRingEquiv.toRingHom
  let j : A →ₐ[B] Polynomial D := e.toAlgHom.comp Polynomial.CAlgHom
  have ji : Function.Injective j := e.injective.comp Polynomial.C_injective
  have jB (b : B) : j (algebraMap B A b) = Polynomial.C (algebraMap B D b) := j.commutes b
  have vj (a : A) : v (j a) = Polynomial.C (ρ a) := by
    change (e.symm (e (Polynomial.C a))).map ρ.toRingHom = _
    simp
  have center (a : A) : v (j (a - algebraMap B A (ρ a))) = 0 := by
    rw [vj, map_sub, ρ.commutes, Algebra.algebraMap_self_apply, sub_self, map_zero]
  have div_in (a : A) (ha : a ≠ 0) (k : Polynomial D) (hk : k ∣ j a) :
      ∃ b : A, j b = k := by
    change k ∣ e (Polynomial.C a) at hk
    have hdv : e.symm k ∣ Polynomial.C a := by simpa using map_dvd e.symm hk
    have hd := natDegree_le_of_dvd hdv (Polynomial.C_ne_zero.mpr ha)
    rw [natDegree_C] at hd
    refine ⟨(e.symm k).coeff 0, ?_⟩
    change e (Polynomial.C ((e.symm k).coeff 0)) = k
    rw [← eq_C_of_natDegree_le_zero hd, e.apply_symm_apply]
  obtain ⟨a₀, ha₀⟩ := hn
  let u := a₀ - algebraMap B A (ρ a₀)
  have hu : u ≠ 0 := sub_ne_zero.mpr ha₀
  have ju : j u ≠ 0 := fun h => hu (ji (h.trans (map_zero j).symm))
  obtain ⟨f, hf, hv, hd, hall⟩ := horizontal_kernel v horiz ⟨j u, ju, center a₀⟩
  obtain ⟨s, hs⟩ := div_in u hu f (hall _ (center a₀))
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hf.ne_zero hs.symm
  have hρs : ρ s = 0 := by
    have h := vj s
    rw [hs, hv] at h
    exact Polynomial.C_injective (h.symm.trans (map_zero Polynomial.C).symm)
  refine ⟨(AlgEquiv.ofBijective (Polynomial.aeval s)
    ⟨pointed_aeval_injective ρ s hs0 hρs, ?_⟩).symm⟩
  intro a
  induction hdegree : (j a).natDegree using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    let t := a - algebraMap B A (ρ a)
    by_cases ht : t = 0
    · exact ⟨Polynomial.C (ρ a), (Polynomial.aeval_C s _).trans (sub_eq_zero.mp ht).symm⟩
    obtain ⟨q, hq⟩ := hall (j t) (center a)
    have hqt : q ∣ j t := ⟨f, hq.trans (mul_comm _ _)⟩
    obtain ⟨b, hb⟩ := div_in t ht q hqt
    have hq0 : q ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hq
      exact ht (ji (hq.trans (map_zero j).symm))
    have hle : (j t).natDegree ≤ (j a).natDegree := by
      dsimp only [t]
      rw [map_sub, jB]
      exact (natDegree_sub_le _ _).trans (by simp)
    rw [hq, natDegree_mul hf.ne_zero hq0] at hle
    obtain ⟨p, hp⟩ := ih (j b).natDegree (by rw [hb]; omega) b rfl
    have he : t = s * b := ji (by rw [hq, map_mul, hs, hb])
    refine ⟨Polynomial.X * p + Polynomial.C (ρ a), ?_⟩
    rw [map_add, map_mul, Polynomial.aeval_X, hp, Polynomial.aeval_C, ← he]
    exact sub_add_cancel _ _

private theorem line_dichotomy {B : Type} [CommRing B] [IsDomain B]
    (F : Polynomial B →ₐ[B] Polynomial B) :
    Function.Injective F ∨ ∀ p, F p = Polynomial.C ((F p).coeff 0) := by
  have he : F = Polynomial.aeval (F Polynomial.X) := by
    apply Polynomial.algHom_ext
    simp
  have deg (p : Polynomial B) :
      (F p).natDegree = p.natDegree * (F Polynomial.X).natDegree := by
    have hp := DFunLike.congr_fun he p
    change F p = p.comp (F Polynomial.X) at hp
    rw [hp, Polynomial.natDegree_comp]
  by_cases h : (F Polynomial.X).natDegree = 0
  · right
    intro p
    exact Polynomial.eq_C_of_natDegree_le_zero (by simp [deg p, h])
  · left
    intro p q hpq
    have hz : F (p-q) = 0 := by rw [map_sub, hpq, sub_self]
    have hd := deg (p-q)
    rw [hz, Polynomial.natDegree_zero] at hd
    have hd' := (mul_eq_zero.mp hd.symm).resolve_right h
    have hc := Polynomial.eq_C_of_natDegree_le_zero hd'.le
    have hid (b : B) : F (Polynomial.C b) = Polynomial.C b := F.commutes b
    rw [hc, hid] at hz
    exact sub_eq_zero.mp (hc.trans hz)

private theorem swap_plane (B : Type) [CommRing B] :
    ∃ τ : Polynomial (Polynomial B) ≃ₐ[B] Polynomial (Polynomial B),
      ∀ d : Polynomial B, τ.symm (Polynomial.C d) =
        Polynomial.aeval (Polynomial.X : Polynomial (Polynomial B)) d := by
  let R := Polynomial (Polynomial B)
  let Y : Polynomial B →ₐ[B] R := Polynomial.aeval Polynomial.X
  let F : R →ₐ[B] R :=
    Polynomial.eval₂AlgHom Y (Polynomial.C Polynomial.X) (fun _ => Commute.all _ _)
  have FC (p : Polynomial B) : F (Polynomial.C p) = Y p := by
    change Polynomial.eval₂ Y.toRingHom (Polynomial.C (Polynomial.X : Polynomial B))
      (Polynomial.C p) = Y.toRingHom p
    apply Polynomial.eval₂_C
  have FX : F Polynomial.X = Polynomial.C (Polynomial.X : Polynomial B) := by
    change Polynomial.eval₂ Y.toRingHom (Polynomial.C (Polynomial.X : Polynomial B))
      Polynomial.X = Polynomial.C (Polynomial.X : Polynomial B)
    apply Polynomial.eval₂_X
  have YX : Y Polynomial.X = Polynomial.X := Polynomial.aeval_X _
  have invol : F.comp F = AlgHom.id B R := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change F (F (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
      rw [FC, YX, FX]
    · change F (F Polynomial.X) = Polynomial.X
      rw [FX, FC, YX]
  exact ⟨AlgEquiv.ofAlgHom F F invol invol, FC⟩

private def cc (B D : Type) [CommRing B] [CommRing D] [Algebra B D] :
    Polynomial D →ₐ[B] D :=
  { Polynomial.constantCoeff with
    commutes' := fun b => by simp [Polynomial.algebraMap_apply] }

theorem relative_plane_cancellation
    {B A : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra B A]
    [UniqueFactorizationMonoid (Polynomial (Polynomial B))]
    (e : Polynomial A ≃ₐ[B] Polynomial (Polynomial B)) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  classical
  let R := Polynomial (Polynomial B)
  let π := cc B (Polynomial B)
  let ρ := (cc B B).comp (π.comp (e.toAlgHom.comp Polynomial.CAlgHom))
  let V : R →ₐ[B] Polynomial B :=
    { (Polynomial.mapRingHom ρ.toRingHom).comp e.symm.toRingEquiv.toRingHom with
      commutes' := fun b => by
        change (e.symm (algebraMap B _ b)).map ρ.toRingHom = _
        rw [AlgEquiv.commutes]
        simp [Polynomial.algebraMap_apply] }
  let z := e Polynomial.X
  have vz : V z = Polynomial.X := by
    change (e.symm (e Polynomial.X)).map ρ.toRingHom = _
    simp
  have hn : ∃ a : A, a ≠ algebraMap B A (ρ a) := by
    by_contra! hall
    have hiρ : Function.Injective ρ.toRingHom := by
      intro a b hab
      change ρ a = ρ b at hab
      exact (hall a).trans ((congrArg (algebraMap B A) hab).trans (hall b).symm)
    have hV : Function.Injective V := by
      intro p q hpq
      apply e.symm.injective
      change (e.symm p).map ρ.toRingHom = (e.symm q).map ρ.toRingHom at hpq
      first
      | exact (Polynomial.map_injective _ hiρ) hpq
      | ext k
        apply hiρ
        simpa only [Polynomial.coeff_map] using congrArg (fun u : Polynomial B => u.coeff k) hpq
    let σ : Polynomial B →ₐ[B] R := Polynomial.aeval z
    have hσ : V.comp σ = AlgHom.id B _ := by
      apply Polynomial.algHom_ext
      change V (Polynomial.aeval z Polynomial.X) = Polynomial.X
      rw [Polynomial.aeval_X, vz]
    have back (u : R) : σ (V u) = u := hV (DFunLike.congr_fun hσ (V u))
    rcases line_dichotomy (π.comp σ) with hin | hc
    · have hπ : π Polynomial.X = 0 := Polynomial.coeff_X_zero
      have hk : V Polynomial.X = 0 :=
        hin ((congrArg π (back Polynomial.X)).trans (hπ.trans (map_zero (π.comp σ)).symm))
      exact Polynomial.X_ne_zero (hV (hk.trans (map_zero V).symm))
    · let u : R := Polynomial.C Polynomial.X
      have hy : (π.comp σ) (V u) = Polynomial.X :=
        (congrArg π (back u)).trans Polynomial.coeff_C_zero
      have hh := hc (V u)
      rw [hy, Polynomial.coeff_X_zero, map_zero] at hh
      exact Polynomial.X_ne_zero hh
  let Z : Polynomial B →ₐ[B] R := Polynomial.aeval Polynomial.X
  rcases line_dichotomy (V.comp Polynomial.CAlgHom) with h | h₁
  · apply cancellation_of_horizontal_section e ρ _ hn
    intro d hd
    exact h (hd.trans (map_zero (V.comp Polynomial.CAlgHom)).symm)
  rcases line_dichotomy (V.comp Z) with h | h₂
  · obtain ⟨τ, hτ⟩ := swap_plane B
    apply cancellation_of_horizontal_section (e.trans τ) ρ _ hn
    intro d hd
    change V (τ.symm (Polynomial.C d)) = 0 at hd
    rw [hτ] at hd
    exact h (hd.trans (map_zero (V.comp Z)).symm)
  let W : Polynomial B →ₐ[B] Polynomial B := Polynomial.aeval 0
  have fixC (p : Polynomial B) (hp : p = Polynomial.C (p.coeff 0)) : W p = p :=
    (congrArg W hp).trans ((Polynomial.aeval_C _ _).trans hp.symm)
  have hWV : W.comp V = V := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change W (V (Polynomial.C Polynomial.X)) = V (Polynomial.C Polynomial.X)
      exact fixC _ (h₁ Polynomial.X)
    · change W (V Polynomial.X) = V Polynomial.X
      apply fixC
      simpa [Z] using h₂ Polynomial.X
  have he := DFunLike.congr_fun hWV z
  change W (V z) = V z at he
  rw [vz] at he
  have hz : (0 : Polynomial B) = Polynomial.X := by simpa [W] using he
  exact (Polynomial.X_ne_zero hz.symm).elim

end OrbitLine



end Problem
