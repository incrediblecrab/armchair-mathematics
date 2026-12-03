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

open MvPolynomial

private theorem fa_fix_axis {σ : Type} {t : σ}
    (H : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (ht : H (X t) = X t)
    (p : Polynomial ℂ) :
    H (Polynomial.aeval (X t) p) = Polynomial.aeval (X t) p := by
  let T : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ := Polynomial.aeval (X t)
  have h : H.comp T = T := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      change H (T (Polynomial.C c)) = T (Polynomial.C c)
      have hc : T (Polynomial.C c) = C c := T.commutes c
      rw [hc]
      exact H.commutes c
    · change H (T Polynomial.X) = T Polynomial.X
      rwa [show T Polynomial.X = X t from Polynomial.aeval_X _]
  exact DFunLike.congr_fun h p

private theorem fa_shear {σ : Type} (k : σ) (v : MvPolynomial σ ℂ)
    (hv : ∀ H : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ,
      (∀ j, j ≠ k → H (X j) = X j) → H v = v) :
    ∃ E : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ,
      (∀ j, j ≠ k → E (X j) = X j) ∧ E (X k) = X k - v := by
  classical
  let S := MvPolynomial σ ℂ
  let F : S →ₐ[ℂ] S := aeval fun j => if j = k then X k - v else X j
  let G : S →ₐ[ℂ] S := aeval fun j => if j = k then X k + v else X j
  have hFX (j : σ) : F (X j) = (if j = k then X k - v else X j) :=
    MvPolynomial.aeval_X _ _
  have hGX (j : σ) : G (X j) = (if j = k then X k + v else X j) :=
    MvPolynomial.aeval_X _ _
  have hF (j : σ) (h : j ≠ k) : F (X j) = X j := (hFX j).trans (if_neg h)
  have hG (j : σ) (h : j ≠ k) : G (X j) = X j := (hGX j).trans (if_neg h)
  have hFk : F (X k) = X k - v := (hFX k).trans (if_pos rfl)
  have hGk : G (X k) = X k + v := (hGX k).trans (if_pos rfl)
  have hFG : F.comp G = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro j
    change F (G (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hGk, map_add, hFk, hv F hF, sub_add_cancel]
    · rw [hG j hj, hF j hj]
  have hGF : G.comp F = AlgHom.id ℂ S := by
    apply MvPolynomial.algHom_ext
    intro j
    change G (F (X j)) = X j
    by_cases hj : j = k
    · subst j
      rw [hFk, map_sub, hGk, hv G hG, add_sub_cancel_right]
    · rw [hF j hj, hG j hj]
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, hF, hFk⟩

private theorem fa_row_step {σ : Type} [Fintype σ] [DecidableEq σ]
    (t k : σ) (htk : t ≠ k) (b : Polynomial ℂ) (a : σ → Polynomial ℂ) :
    ∃ E : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ,
      E (Polynomial.aeval (X t) b + ∑ j, Polynomial.aeval (X t) (a j) * X j) =
        Polynomial.aeval (X t) b +
          ∑ j, Polynomial.aeval (X t) (if j = k then a k else a j % a k) * X j := by
  let S := MvPolynomial σ ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  let U := (Finset.univ : Finset σ).erase k
  let off := fun f : σ → Polynomial ℂ => ∑ j ∈ U, T (f j) * X j
  let Q := fun j => a j / a k
  let u := fun j => if j = k then a k else a j % a k
  have fixOff (H : S →ₐ[ℂ] S) (hH : ∀ j, j ≠ k → H (X j) = X j)
      (f : σ → Polynomial ℂ) : H (off f) = off f := by
    dsimp only [off]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, show H (T (f j)) = T (f j) from fa_fix_axis H (hH t htk) _,
      hH j (Finset.mem_erase.mp hj).1]
  obtain ⟨E, hE, hEk⟩ := fa_shear k (off Q) (fun H hH => fixOff H hH Q)
  have fixT (p : Polynomial ℂ) : E (T p) = T p :=
    fa_fix_axis E.toAlgHom (hE t htk) p
  have hOff : E (off a) = off a := fixOff E.toAlgHom hE a
  have sep (f : σ → Polynomial ℂ) :
      (∑ j, T (f j) * X j) = off f + T (f k) * X k :=
    (Finset.sum_erase_add (s := Finset.univ) (fun j => T (f j) * X j)
      (Finset.mem_univ k)).symm
  have hu : off u = off a - T (a k) * off Q := by
    dsimp only [off]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hm : a j % a k + a k * Q j = a j := EuclideanDomain.mod_add_div _ _
    have he := congrArg T hm
    rw [map_add, map_mul] at he
    rw [show u j = a j % a k from if_neg hjk]
    linear_combination (X j) * he
  refine ⟨E, ?_⟩
  change E (T b + ∑ j, T (a j) * X j) = T b + ∑ j, T (u j) * X j
  rw [sep a, sep u, map_add, fixT b, map_add, hOff, map_mul, fixT (a k), hEk,
    hu, show u k = a k by simp [u]]
  ring

private theorem fa_axis_dvd {σ : Type} (t : σ) (z : ℂ) (p : Polynomial ℂ) :
    (X t - C z : MvPolynomial σ ℂ) ∣ Polynomial.aeval (X t) p - C (p.eval z) := by
  let T : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ := Polynomial.aeval (X t)
  have hd : Polynomial.X - Polynomial.C z ∣ p - Polynomial.C (p.eval z) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
  have hC (c : ℂ) : T (Polynomial.C c) = C c := T.commutes c
  have hX : T Polynomial.X = X t := Polynomial.aeval_X _
  simpa only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    map_sub, hC, hX] using (map_dvd T.toRingHom hd)

private theorem fa_cancel_factor {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t : Fin (n+1)) (z c : ℂ) (hd : X t - C z ∣ e Polynomial.X - C c) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  let ρ : A →+* MvPolynomial (Fin (n+1)) ℂ := e.toAlgHom.toRingHom.comp Polynomial.C
  have hρ : Function.Injective ρ := e.injective.comp Polynomial.C_injective
  letI : IsDomain A := Function.Injective.isDomain ρ hρ
  have hi : Irreducible (e Polynomial.X - C c) := by
    have hc : e (Polynomial.C (algebraMap ℂ A c)) = C c := e.commutes c
    rw [← hc, ← map_sub]
    exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr (Polynomial.irreducible_X_sub_C _)
  have hn : ¬ IsUnit (X t - C z : MvPolynomial (Fin (n+1)) ℂ) := by
    intro h
    have hh := h.map (eval (fun _ : Fin (n+1) => z))
    simp at hh
  obtain ⟨q, hq⟩ := hd
  have hu : IsUnit q := (hi.isUnit_or_isUnit hq).resolve_left hn
  have hq0 : q.totalDegree = 0 := by
    obtain ⟨u, rfl⟩ := hu
    have h := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
    simp at h
    omega
  have hx : (X t - C z : MvPolynomial (Fin (n+1)) ℂ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have he : e Polynomial.X = (X t - C z) * q + C c := by rw [← hq, sub_add_cancel]
  apply cancellation_of_quadratic_slice n A e
  rw [he]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem fa_cancel_single {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t k : Fin (n+1)) (htk : t ≠ k) (b d : Polynomial ℂ) (hd : d ≠ 0)
    (hs : e Polynomial.X = Polynomial.aeval (X t) b + Polynomial.aeval (X t) d * X k) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  let S := MvPolynomial (Fin (n+1)) ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  change e Polynomial.X = T b + T d * X k at hs
  by_cases h0 : d.natDegree = 0
  · let c := d.coeff 0
    have hdc : d = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc : c ≠ 0 := by
      intro hz
      exact hd (hdc.trans (by rw [hz, map_zero]))
    have hTd : T d = C c := hdc ▸ T.commutes c
    let v : S := C c⁻¹ * T b
    obtain ⟨G, hG, hGk⟩ := fa_shear k v (by
      intro H hH
      change H (C c⁻¹ * T b) = C c⁻¹ * T b
      rw [map_mul, show H (C c⁻¹) = C c⁻¹ from H.commutes _,
        show H (T b) = T b from fa_fix_axis H (hH t htk) b])
    have hGb : G (T b) = T b := fa_fix_axis G.toAlgHom (hG t htk) b
    have hOne : (C c : S) * C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have hshape : (e.trans G) Polynomial.X = C c * X k := by
      change G (e Polynomial.X) = C c * X k
      rw [hs, hTd, map_add, hGb, map_mul, show G (C c) = C c from G.commutes c, hGk]
      change T b + C c * (X k - (C c⁻¹ * T b)) = C c * X k
      rw [mul_sub, ← mul_assoc, hOne, one_mul]
      ring
    apply cancellation_of_quadratic_slice n A (e.trans G)
    rw [hshape]
    exact (totalDegree_mul _ _).trans (by simp)
  · have hdeg : d.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hd]
      exact_mod_cast h0
    obtain ⟨z, hz⟩ : ∃ z : ℂ, d.IsRoot z := IsAlgClosed.exists_root d hdeg
    have hval : d.eval z = 0 := hz
    have hdiv : X t - C z ∣ T d := by simpa [hval, T] using fa_axis_dvd t z d
    apply fa_cancel_factor e t z (b.eval z)
    rw [hs, add_sub_right_comm]
    exact dvd_add (fa_axis_dvd t z b) (dvd_mul_of_dvd_left hdiv _)

theorem cancellation_of_slice_affine_over_one_variable {n : ℕ} {A : Type}
    [CommRing A] [Algebra ℂ A] (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (t : Fin (n+1)) (b : Polynomial ℂ) (a : Fin (n+1) → Polynomial ℂ) (hat : a t = 0)
    (hs : e Polynomial.X = Polynomial.aeval (X t) b +
      ∑ j, Polynomial.aeval (X t) (a j) * X j) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let I := Fin (n+1)
  let S := MvPolynomial I ℂ
  let T : Polynomial ℂ →ₐ[ℂ] S := Polynomial.aeval (X t)
  have go (m : ℕ) : ∀ (v : I → Polynomial ℂ) (k : I) (E : Polynomial A ≃ₐ[ℂ] S),
      v t = 0 → v k ≠ 0 → (v k).natDegree = m →
      E Polynomial.X = T b + ∑ j, T (v j) * X j →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v k E hvt hvk hm he
      have htk : t ≠ k := fun h => hvk ((congrArg v h).symm.trans hvt)
      let u := fun j => if j = k then v k else v j % v k
      obtain ⟨F, hF⟩ := fa_row_step t k htk b v
      let E' := E.trans F
      have he' : E' Polynomial.X = T b + ∑ j, T (u j) * X j := by
        change F (E Polynomial.X) = _
        rw [he]
        exact hF
      have hut : u t = 0 := by simp [u, htk, hvt]
      by_cases hj : ∃ j, j ≠ k ∧ u j ≠ 0
      · obtain ⟨j, hjk, huj⟩ := hj
        have hr : v j % v k ≠ 0 := by simpa [u, hjk] using huj
        have hl : (v j % v k).degree < (v k).degree := by
          first
          | exact Polynomial.degree_mod_lt _ hvk
          | exact Polynomial.degree_mod_lt _ _ hvk
          | exact EuclideanDomain.mod_lt _ hvk
          | exact Polynomial.mod_lt _ hvk
          | exact?
        rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hvk] at hl
        have hl' : (v j % v k).natDegree < (v k).natDegree := by
          first | exact WithBot.coe_lt_coe.mp hl | exact_mod_cast hl
        have hlt : (u j).natDegree < m := by
          simpa only [u, if_neg hjk, hm] using hl'
        exact ih (u j).natDegree hlt u j E' hut huj rfl he'
      · have hoff (j : I) (hjk : j ≠ k) : u j = 0 := by
          by_contra hn
          exact hj ⟨j, hjk, hn⟩
        have hsum : (∑ j, T (u j) * X j) = T (u k) * X k := by
          refine Finset.sum_eq_single k ?_ ?_
          · intro j _ hjk
            rw [hoff j hjk, map_zero, zero_mul]
          · intro hk
            exact (hk (Finset.mem_univ k)).elim
        apply fa_cancel_single E' t k htk b (v k) hvk
        change E' Polynomial.X = T b + T (v k) * X k
        simpa only [hsum, show u k = v k from if_pos rfl] using he'
  by_cases hn : ∃ k, a k ≠ 0
  · obtain ⟨k, hk⟩ := hn
    exact go _ a k e hat hk rfl hs
  · have hz (j : I) : a j = 0 := by
      by_contra hj
      exact hn ⟨j, hj⟩
    apply fa_cancel_factor e t 0 (b.eval 0)
    simpa only [hs, hz, map_zero, zero_mul, Finset.sum_const_zero, add_zero] using
      (fa_axis_dvd t 0 b)



end Problem
