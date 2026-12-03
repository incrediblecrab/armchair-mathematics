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

private noncomputable def sc_projection {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  e.toAlgHom.comp (Polynomial.CAlgHom.comp ((qc_cc A).comp e.symm.toAlgHom))

private theorem sc_separate {r m : ℕ} (u : Fin m → MvPolynomial (Fin r) ℂ)
    (hu : ∀ j, (u j).totalDegree ≤ 1)
    (hn : ∀ x : Fin r → ℂ, ¬ (∀ j, eval x (u j) = 0)) :
    ∃ c : Fin m → ℂ, (∑ j, C (c j) * u j) = 1 := by
  classical
  have hlin (j : Fin m) := qc_affine (u j) (hu j)
  choose L hL using hlin
  let M := LinearMap.pi L
  let b := fun j => eval 0 (u j)
  have he (x : Fin r → ℂ) : (fun j => eval x (u j)) = b + M x := by
    funext j
    exact hL j x
  have hb : b ∉ M.range := by
    rintro ⟨x, hx⟩
    apply hn (-x)
    have hz : (fun j => eval (-x) (u j)) = 0 := by
      rw [he, map_neg, hx, add_neg_cancel]
    exact fun j => congrFun hz j
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hb
  let g := (f b)⁻¹ • f
  have hg1 : g b = 1 := by simp [g, hf, smul_eq_mul]
  have hg0 (x : Fin r → ℂ) : g (M x) = 0 := by
    have hz : f (M x) = 0 := hk (LinearMap.mem_range_self M x)
    simp [g, hz]
  have expand (y : Fin m → ℂ) : (∑ j, g (Pi.single j 1) * y j) = g y := by
    calc
      _ = ∑ j, g (Pi.single j (y j)) := by
        apply Finset.sum_congr rfl
        intro j _
        have hh : (Pi.single j (y j) : Fin m → ℂ) = y j • Pi.single j 1 := by
          ext k
          by_cases h : k = j
          · subst k; simp
          · simp [h]
        rw [hh, map_smul, smul_eq_mul, mul_comm]
      _ = g y := by rw [← map_sum, Finset.univ_sum_single]
  refine ⟨fun j => g (Pi.single j 1), MvPolynomial.funext fun x => ?_⟩
  simp only [map_sum, map_mul, eval_C, map_one]
  rw [expand (fun j => eval x (u j)), he, map_add, hg0, add_zero, hg1]

/-- If the slice belongs to the algebra generated by quadratics whose normalized
differences from their zero-section values are affine, a constant linear
combination of those quadratics is itself a translated slice. -/
theorem cancellation_of_affine_section_secants
    (n m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (q u : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (p : MvPolynomial (Fin m) ℂ)
    (hp : aeval q p = e Polynomial.X)
    (hq : ∀ j, (q j).totalDegree ≤ 2) (hu : ∀ j, (u j).totalDegree ≤ 1)
    (hsec : ∀ j, q j - e (Polynomial.C ((e.symm (q j)).coeff 0)) = e Polynomial.X * u j) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let s : R := e Polynomial.X
  let ρ := sc_projection e
  let F : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R := aeval q
  change F p = s at hp
  change ∀ j, q j - ρ (q j) = s * u j at hsec
  letI : Nontrivial A := (e.toAlgHom.toRingHom.comp Polynomial.C).domain_nontrivial
  have hs : s ≠ 0 := by
    intro h
    have hh : e Polynomial.X = e 0 := by simpa only [map_zero] using h
    exact Polynomial.X_ne_zero (e.injective hh)
  have hρ : ρ s = 0 := by
    change e (Polynomial.C (qc_cc A (e.symm (e Polynomial.X)))) = 0
    simp only [e.symm_apply_apply,
      show qc_cc A Polynomial.X = 0 from Polynomial.coeff_X_zero, map_zero]
  have hC (z : ℂ) : ρ (C z) = C z := ρ.commutes z
  have hn (x : Fin (n + 1) → ℂ) : ¬ (∀ j, eval x (u j) = 0) := by
    intro hx
    have ind (a : MvPolynomial (Fin m) ℂ) :
        ∃ v : R, F a - ρ (F a) = s * v ∧ eval x v = 0 := by
      induction a using MvPolynomial.induction_on with
      | C z =>
        refine ⟨0, ?_, map_zero _⟩
        rw [show F (C z) = C z from F.commutes z, hC, sub_self, mul_zero]
      | add a b ha hb =>
        obtain ⟨v, hv, hv0⟩ := ha
        obtain ⟨w, hw, hw0⟩ := hb
        refine ⟨v + w, ?_, by simp [hv0, hw0]⟩
        simp only [map_add]
        linear_combination hv + hw
      | mul_X a j ha =>
        obtain ⟨v, hv, hv0⟩ := ha
        refine ⟨v * q j + ρ (F a) * u j, ?_, by simp [hv0, hx j]⟩
        simp only [map_mul, show F (X j) = q j from aeval_X _ _]
        linear_combination (q j) * hv + (ρ (F a)) * (hsec j)
    obtain ⟨v, hv, hv0⟩ := ind p
    rw [hp, hρ, sub_zero] at hv
    have hv1 : v = 1 := by
      apply mul_left_cancel₀ hs
      simpa only [mul_one] using hv.symm
    rw [hv1, map_one] at hv0
    exact one_ne_zero hv0
  obtain ⟨c, hc⟩ := sc_separate u hu hn
  let l : R := ∑ j, C (c j) * q j
  have hdiff : l - ρ l = s := by
    calc
      _ = ∑ j, C (c j) * (q j - ρ (q j)) := by
        simp only [l, map_sum, map_mul, hC, mul_sub, Finset.sum_sub_distrib]
      _ = s * (∑ j, C (c j) * u j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hsec j]
        ring
      _ = s := by rw [hc, mul_one]
  let a := qc_cc A (e.symm l)
  have hl : l = e Polynomial.X + e (Polynomial.C a) := sub_eq_iff_eq_add.mp hdiff
  let E := ((Polynomial.algEquivAevalXAddC a).restrictScalars ℂ).trans e
  have hE : E Polynomial.X = l := by
    change e (Polynomial.algEquivAevalXAddC a Polynomial.X) = l
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, map_add, ← hl]
  apply cancellation_of_quadratic_slice n A E
  rw [hE]
  change (∑ j, C (c j) * q j).totalDegree ≤ 2
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j _
  have hm : (C (c j) * q j).totalDegree ≤ (C (c j) : R).totalDegree + (q j).totalDegree := by
    first | exact totalDegree_mul _ _ | exact totalDegree_mul_le _ _ | exact?
  exact (by simpa using hm : (C (c j) * q j).totalDegree ≤ (q j).totalDegree).trans (hq j)

/-- In particular, take `q` to be all the coordinate variables: a counterexample
must have some coordinate whose zero-section projection has degree greater than
both four and one plus the slice degree. -/
theorem cancellation_of_bounded_zero_section
    (n m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (q : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (p : MvPolynomial (Fin m) ℂ)
    (hp : aeval q p = e Polynomial.X) (hq : ∀ j, (q j).totalDegree ≤ 2)
    (hd : ∀ j, (e (Polynomial.C ((e.symm (q j)).coeff 0))).totalDegree ≤
      max 4 ((e Polynomial.X).totalDegree + 1)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  by_cases hlow : (e Polynomial.X).totalDegree ≤ 2
  · exact cancellation_of_quadratic_slice n A e hlow
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let s : R := e Polynomial.X
  let ρ := sc_projection e
  change ¬ s.totalDegree ≤ 2 at hlow
  change ∀ j, (ρ (q j)).totalDegree ≤ max 4 (s.totalDegree + 1) at hd
  have hs : s ≠ 0 := by
    intro hz
    simp [hz] at hlow
  have hdiv (j : Fin m) : ∃ v : R, q j - ρ (q j) = s * v := by
    obtain ⟨t, ht⟩ := Polynomial.X_dvd_sub_C (p := e.symm (q j))
    refine ⟨e t, ?_⟩
    change q j - e (Polynomial.C (qc_cc A (e.symm (q j)))) = e Polynomial.X * e t
    simpa only [map_sub, e.apply_symm_apply, map_mul] using congrArg e ht
  choose u hu using hdiv
  apply cancellation_of_affine_section_secants n m A e q u p hp hq _ hu
  intro j
  by_cases hz : u j = 0
  · simp [hz]
  have hne := mul_ne_zero hs hz
  have hm : (s * u j).totalDegree = s.totalDegree + (u j).totalDegree := by
    first
    | exact totalDegree_mul_of_isDomain hs hz
    | exact totalDegree_mul_of_ne_zero hs hz
    | exact totalDegree_mul_of_isDomain hne
    | exact totalDegree_mul hs hz
    | exact?
  have hb : (q j - ρ (q j)).totalDegree ≤ max (q j).totalDegree (ρ (q j)).totalDegree := by
    first
    | exact totalDegree_sub _ _
    | exact totalDegree_sub_le _ _
    | simpa [sub_eq_add_neg] using totalDegree_add (q j) (-(ρ (q j)))
    | exact?
  rw [hu j, hm] at hb
  have := hq j
  have := hd j
  omega



end Problem
