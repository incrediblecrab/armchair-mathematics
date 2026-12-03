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

open MvPolynomial

private theorem pl_exp {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (j : σ) (hj : pderiv j f = 0)
    (d : σ →₀ ℕ) (hd : d ∈ f.support) : d j = 0 := by
  classical
  by_contra hn
  let m := d - Finsupp.single j 1
  have he : m + Finsupp.single j 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hc := congrArg (fun a : MvPolynomial σ B => a.coeff m) hj
  change ((pderiv j) f).coeff m = 0 at hc
  rw [coeff_pderiv, he] at hc
  apply (mem_support_iff.mp hd)
  calc
    f.coeff d = f.coeff d * (((m j : B) + 1) * u (m j)) := by
      rw [mul_comm ((m j : B) + 1), hu, mul_one]
    _ = 0 := by rw [← mul_assoc, hc, zero_mul]

private theorem pl_const {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (f : MvPolynomial σ B) (hf : ∀ j, pderiv j f = 0) :
    f = C (f.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · subst d; simp
  · have hc : f.coeff d = 0 := by
      by_contra hn
      exact hd (Finsupp.ext fun j => pl_exp u hu f j (hf j) d (mem_support_iff.mpr hn))
    simp [hc, Ne.symm hd]

private theorem pl_primitive {σ B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (i : σ) (f : MvPolynomial σ B) :
    ∃ H : MvPolynomial σ B, pderiv i H = f ∧
      ∀ j : σ, j ≠ i → pderiv j f = 0 → pderiv j H = 0 := by
  classical
  let term (d : σ →₀ ℕ) : MvPolynomial σ B :=
    monomial (d + Finsupp.single i 1) (f.coeff d * u (d i))
  refine ⟨∑ d ∈ f.support, term d, ?_, ?_⟩
  · calc
      _ = ∑ d ∈ f.support, monomial d (f.coeff d) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp [term, pderiv_monomial, Finsupp.add_apply, mul_assoc, hu]
      _ = f := f.as_sum.symm
  · intro j hji hj
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    simp [term, pderiv_monomial, Finsupp.add_apply, Finsupp.single_eq_of_ne hji,
      pl_exp u hu f j hj d hd]

private theorem pl_hamiltonian {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (p q : MvPolynomial (Fin 2) B) (hdiv : pderiv 0 p + pderiv 1 q = 0) :
    ∃ h : MvPolynomial (Fin 2) B, pderiv 0 h = -q ∧ pderiv 1 h = p := by
  obtain ⟨T, hT, _⟩ := pl_primitive u hu 1 p
  let E := q + pderiv 0 T
  have hE : pderiv 1 E = 0 := by
    rw [show E = q + pderiv 0 T from rfl, map_add, pderiv_comm 1 0, hT, add_comm, hdiv]
  obtain ⟨U, hU, hU'⟩ := pl_primitive u hu 0 E
  refine ⟨T - U, ?_, ?_⟩
  · rw [map_sub, hU]
    dsimp only [E]
    ring
  · rw [map_sub, hT, hU' 1 (by decide) hE, sub_zero]

private theorem pl_lt {σ B : Type*} [CommRing B]
    (i : σ) (f : MvPolynomial σ B) (hi : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  have ht (d : σ →₀ ℕ) (hd : d ∈ (pderiv i f).support) :
      (d.sum fun _ k => k) + 1 ≤ f.totalDegree := by
    have hc : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
      intro hz
      exact mem_support_iff.mp hd (by rw [coeff_pderiv, hz, zero_mul])
    have H := le_totalDegree (mem_support_iff.mpr hc)
    simpa only [Finsupp.sum_add_index' (h := fun (_ : σ) (m : ℕ) => m)
      (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index
      (h := fun (_ : σ) (m : ℕ) => m) (by rfl)] using H
  cases hN : f.totalDegree with
  | zero =>
    exfalso
    apply hi
    ext d
    by_contra hn
    have hc : (pderiv i f).coeff d ≠ 0 := by simpa using hn
    have := ht d (mem_support_iff.mpr hc)
    omega
  | succ k =>
    apply Nat.lt_succ_of_le
    change (pderiv i f).support.sup _ ≤ k
    exact Finset.sup_le fun d hd => by have := ht d hd; omega

private theorem pl_int {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (F : Polynomial B) : ∃ G : Polynomial B, G.derivative = F := by
  induction F using Polynomial.induction_on' with
  | add F H hF hH =>
    obtain ⟨G, rfl⟩ := hF
    obtain ⟨K, rfl⟩ := hH
    exact ⟨G + K, Polynomial.derivative_add⟩
  | monomial n b =>
    refine ⟨Polynomial.monomial (n+1) (b * u n), ?_⟩
    simp [mul_assoc, hu]

private theorem pl_step {B : Type*} [CommRing B]
    (p q s f : MvPolynomial (Fin 2) B)
    (hdiv : pderiv 0 p + pderiv 1 q = 0)
    (hs : p * pderiv 0 s + q * pderiv 1 s = 1)
    (hf : p * pderiv 0 f + q * pderiv 1 f = 0) :
    ∃ g : MvPolynomial (Fin 2) B,
      pderiv 0 f = -q * g ∧ pderiv 1 f = p * g ∧
      p * pderiv 0 g + q * pderiv 1 g = 0 := by
  let g := pderiv 0 s * pderiv 1 f - pderiv 1 s * pderiv 0 f
  have hx : pderiv 0 f = -q * g := by
    dsimp only [g]
    linear_combination (pderiv 0 s) * hf - (pderiv 0 f) * hs
  have hy : pderiv 1 f = p * g := by
    dsimp only [g]
    linear_combination (pderiv 1 s) * hf - (pderiv 1 f) * hs
  refine ⟨g, hx, hy, ?_⟩
  have H := pderiv_comm 0 1 f
  rw [hy, hx, Derivation.leibniz, Derivation.leibniz, map_neg] at H
  simp only [smul_eq_mul] at H
  linear_combination H - g * hdiv

private theorem pl_chain {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (δ : Derivation B R R) (h : R) (F : Polynomial B) :
    δ (Polynomial.aeval h F) = δ h * Polynomial.aeval h F.derivative := by
  let good := fun G : Polynomial B =>
    δ (Polynomial.aeval h G) = δ h * Polynomial.aeval h G.derivative
  have hc (b : B) : good (Polynomial.C b) := by simp [good]
  have hx : good Polynomial.X := by simp [good]
  have hm {G H : Polynomial B} (hg : good G) (hh : good H) : good (G * H) := by
    dsimp only [good] at *
    rw [map_mul, Derivation.leibniz, hg, hh, Polynomial.derivative_mul]
    simp only [map_add, map_mul, smul_eq_mul]
    ring
  have hpow (k : ℕ) : good (Polynomial.X ^ k) := by
    induction k with
    | zero => simpa using hc 1
    | succ k ih => simpa [pow_succ] using hm ih hx
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh, mul_add]
  | monomial n b =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact hm (hc b) (hpow n)

theorem plane_kernel_of_div_free_slice {B : Type*} [CommRing B] [IsDomain B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (p q s : MvPolynomial (Fin 2) B)
    (hdiv : pderiv 0 p + pderiv 1 q = 0)
    (hs : p * pderiv 0 s + q * pderiv 1 s = 1) :
    ∃ h : MvPolynomial (Fin 2) B, pderiv 0 h = -q ∧ pderiv 1 h = p ∧
      ∀ f : MvPolynomial (Fin 2) B, p * pderiv 0 f + q * pderiv 1 f = 0 ↔
        ∃ F : Polynomial B, f = Polynomial.aeval h F := by
  obtain ⟨h, hx, hy⟩ := pl_hamiltonian u hu p q hdiv
  refine ⟨h, hx, hy, fun f => ⟨?_, ?_⟩⟩
  · suffices H : ∀ (k : ℕ) (a : MvPolynomial (Fin 2) B), a.totalDegree = k →
        p * pderiv 0 a + q * pderiv 1 a = 0 →
          ∃ F : Polynomial B, a = Polynomial.aeval h F from H _ f rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha hDa
      obtain ⟨g, gx, gy, hDg⟩ := pl_step p q s a hdiv hs hDa
      have repr : ∃ F : Polynomial B, g = Polynomial.aeval h F := by
        by_cases hg : g = 0
        · exact ⟨0, by simp [hg]⟩
        refine ih _ ?_ g rfl hDg
        rw [← ha]
        by_cases hp : p = 0
        · have hq : q ≠ 0 := by intro hq; simp [hp, hq] at hs
          have H := pl_lt 0 a (by rw [gx]; exact mul_ne_zero (neg_ne_zero.mpr hq) hg)
          rw [gx, totalDegree_mul_of_isDomain (neg_ne_zero.mpr hq) hg] at H
          omega
        · have H := pl_lt 1 a (by rw [gy]; exact mul_ne_zero hp hg)
          rw [gy, totalDegree_mul_of_isDomain hp hg] at H
          omega
      obtain ⟨F, hF⟩ := repr
      obtain ⟨G, hG⟩ := pl_int u hu F
      let r := a - Polynomial.aeval h G
      have hr : r = C (r.coeff 0) := pl_const u hu r (by
        intro i
        fin_cases i
        · change pderiv (0 : Fin 2) r = 0
          rw [show r = a - Polynomial.aeval h G from rfl, map_sub, pl_chain,
            gx, hx, hG, ← hF, sub_self]
        · change pderiv (1 : Fin 2) r = 0
          rw [show r = a - Polynomial.aeval h G from rfl, map_sub, pl_chain,
            gy, hy, hG, ← hF, sub_self])
      refine ⟨Polynomial.C (r.coeff 0) + G, ?_⟩
      rw [map_add, Polynomial.aeval_C]
      exact sub_eq_iff_eq_add.mp hr
  · rintro ⟨F, rfl⟩
    rw [pl_chain, pl_chain, hx, hy]
    ring

private noncomputable def pj {B : Type*} [CommRing B] (f g : MvPolynomial (Fin 2) B) :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

private noncomputable def pv {B : Type*} [CommRing B] (p q f : MvPolynomial (Fin 2) B) :=
  p * pderiv 0 f + q * pderiv 1 f

private theorem pj_transport {B : Type*} [CommRing B]
    (p q f g : MvPolynomial (Fin 2) B) :
    pv p q (pj f g) + (pderiv 0 p + pderiv 1 q) * pj f g =
      pj (pv p q f) g + pj f (pv p q g) := by
  simp only [pv, pj, map_sub, map_add, Derivation.leibniz, smul_eq_mul,
    pderiv_comm (1 : Fin 2) 0]
  ring

private theorem pv_cylinder {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B) :
    let D := fun f => e (Polynomial.derivative (e.symm f))
    ∀ f, D f = pv (D (X 0)) (D (X 1)) f := by
  intro D f
  have hc (b : B) : D (C b) = 0 := by
    change e (Polynomial.derivative (e.symm (algebraMap B _ b))) = 0
    rw [AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  have hx (i : Fin 2) : D (X i) = pv (D (X 0)) (D (X 1)) (X i) := by
    fin_cases i
    · change D (X 0) = pv _ _ (X (0 : Fin 2))
      simp [pv, pderiv_X]
    · change D (X 1) = pv _ _ (X (1 : Fin 2))
      simp [pv, pderiv_X]
  have hadd (a b) : D (a + b) = D a + D b := by simp [D]
  have hmul (a b) : D (a * b) = D a * b + a * D b := by
    simp [D, Polynomial.derivative_mul, mul_comm, add_comm]
  induction f using MvPolynomial.induction_on with
  | C b => simp [hc, pv]
  | add a b ha hb => simp [hadd, ha, hb, pv]; ring
  | mul_X a i ha =>
    rw [hmul, ha, hx i]
    simp only [pv, Derivation.leibniz, smul_eq_mul]
    ring

private theorem cyl_drop {A : Type*} [CommRing A] (a : Polynomial A) :
    a.derivative = 0 ∨ a.derivative.natDegree < a.natDegree := by
  by_cases hz : a.natDegree = 0
  · left
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hz
    simp
  · exact Or.inr (Polynomial.natDegree_derivative_lt hz)

private theorem cyl_no_eigen {A : Type*} [CommRing A] [IsDomain A]
    (a d : Polynomial A) (ha : a ≠ 0) (he : a.derivative + d * a = 0) : d = 0 := by
  by_contra hd
  rcases cyl_drop a with hz | hlt
  · exact mul_ne_zero hd ha (by simpa [hz] using he)
  · have eqn : a.derivative = -(d * a) := by linear_combination he
    have hn := congrArg Polynomial.natDegree eqn
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul hd ha] at hn
    omega

theorem plane_cylinder_divergence {B A : Type*} [CommRing B] [Nontrivial B]
    [CommRing A] [IsDomain A] [Algebra B A]
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B) :
    let D := fun f => e (Polynomial.derivative (e.symm f))
    pderiv 0 (D (X 0)) + pderiv 1 (D (X 1)) = 0 := by
  intro D
  let p := D (X 0)
  let q := D (X 1)
  let d := pderiv 0 p + pderiv 1 q
  change d = 0
  have hD (f) : D f = pv p q f := pv_cylinder e f
  have eigen (a) (ha : a ≠ 0) (he : D a + d * a = 0) : d = 0 := by
    have H := congrArg e.symm he
    change e.symm (e (Polynomial.derivative (e.symm a)) + d * a) = e.symm 0 at H
    rw [map_add, e.symm_apply_apply, map_mul, map_zero] at H
    have h := cyl_no_eigen (e.symm a) (e.symm d)
      (by simpa only [map_zero] using e.symm.injective.ne ha) H
    exact e.symm.injective (by simpa only [map_zero] using h)
  have drop (a) : D a = 0 ∨ (e.symm (D a)).natDegree < (e.symm a).natDegree := by
    rcases cyl_drop (e.symm a) with h | h
    · left; simp [D, h]
    · right; simpa only [D, e.symm_apply_apply] using h
  by_contra hd
  have allj (n : ℕ) : ∀ f g : MvPolynomial (Fin 2) B,
      (e.symm f).natDegree + (e.symm g).natDegree = n → pj f g = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro f g hn
      have hf : pj (D f) g = 0 := by
        rcases drop f with h | h
        · simp [h, pj]
        · exact ih _ (by omega) (D f) g rfl
      have hg : pj f (D g) = 0 := by
        rcases drop g with h | h
        · simp [h, pj]
        · exact ih _ (by omega) f (D g) rfl
      by_contra ha
      apply hd (eigen _ ha ?_)
      change D (pj f g) + (pderiv 0 p + pderiv 1 q) * pj f g = 0
      calc
        _ = pj (D f) g + pj f (D g) := by simp only [hD, pj_transport]
        _ = 0 := by rw [hf, hg, zero_add]
  have H := allj _ (X 0) (X 1) rfl
  simp [pj, pderiv_X] at H

private theorem pc_constant {T : Type*} [CommRing T]
    (u : ℕ → T) (hu : ∀ k : ℕ, u k * ((k : T) + 1) = 1)
    (F : Polynomial T) (hd : F.derivative = 0) : F = Polynomial.C (F.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have H := congrArg (fun G : Polynomial T => G.coeff k) hd
    change F.derivative.coeff k = 0 at H
    rw [Polynomial.coeff_derivative] at H
    rw [Polynomial.coeff_C_succ]
    calc
      F.coeff (k + 1) = F.coeff (k + 1) * (((k : T) + 1) * u k) := by
        rw [mul_comm ((k : T) + 1), hu, mul_one]
      _ = 0 := by rw [← mul_assoc, H, zero_mul]

private theorem pc_injective {B : Type*} [CommRing B]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (s h : MvPolynomial (Fin 2) B)
    (hj : pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h = 1) :
    Function.Injective (Polynomial.aeval (R := B) h) := by
  have vanish (n : ℕ) : ∀ F : Polynomial B, F.natDegree = n →
      Polynomial.aeval h F = 0 → F = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hn hz
      have hd : Polynomial.aeval h F.derivative = 0 := by
        calc
          _ = (pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h) *
                Polynomial.aeval h F.derivative := by rw [hj, one_mul]
          _ = pderiv 0 s * pderiv 1 (Polynomial.aeval h F) -
                pderiv 1 s * pderiv 0 (Polynomial.aeval h F) := by
            rw [pl_chain, pl_chain]
            ring
          _ = 0 := by simp [hz]
      have hder : F.derivative = 0 := by
        by_cases H : F.natDegree = 0
        · obtain ⟨b, rfl⟩ := Polynomial.natDegree_eq_zero.mp H
          simp
        · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt H) _ rfl hd
      have hc := pc_constant u hu F hder
      have H := (congrArg (Polynomial.aeval h) hc).symm.trans hz
      rw [Polynomial.aeval_C] at H
      change C (F.coeff 0) = (0 : MvPolynomial (Fin 2) B) at H
      have H0 : F.coeff 0 = 0 := by
        simpa using congrArg (constantCoeff : MvPolynomial (Fin 2) B →+* B) H
      exact hc.trans (by rw [H0, map_zero])
  intro F G hFG
  exact sub_eq_zero.mp (vanish _ (F - G) rfl (by rw [map_sub, hFG, sub_self]))

private theorem pc_extract {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (u : ℕ → B) (hu : ∀ k : ℕ, u k * ((k : B) + 1) = 1)
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B)
    (s h : MvPolynomial (Fin 2) B)
    (hj : pderiv 0 s * pderiv 1 h - pderiv 1 s * pderiv 0 h = 1)
    (hk : ∀ f : MvPolynomial (Fin 2) B, e (Polynomial.derivative (e.symm f)) = 0 ↔
      ∃ F : Polynomial B, f = Polynomial.aeval h F) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  let y := (e.symm h).coeff 0
  let m : A →ₐ[B] MvPolynomial (Fin 2) B := e.toAlgHom.comp Polynomial.CAlgHom
  have hm : Function.Injective m := e.injective.comp Polynomial.C_injective
  have hd := (hk h).mpr ⟨Polynomial.X, (Polynomial.aeval_X h).symm⟩
  have hd' : (e.symm h).derivative = 0 := e.injective (hd.trans (map_zero e).symm)
  have hc : e.symm h = Polynomial.C y := pc_constant (fun k => algebraMap B A (u k))
    (fun k => by simpa using congrArg (algebraMap B A) (hu k)) _ hd'
  have hy : m y = h := by
    change e (Polynomial.C y) = h
    rw [← hc, e.apply_symm_apply]
  have comm (F : Polynomial B) : m (Polynomial.aeval y F) = Polynomial.aeval h F := by
    induction F using Polynomial.induction_on' with
    | add F G hF hG => simp [hF, hG]
    | monomial n b => simp [← Polynomial.C_mul_X_pow_eq_monomial, hy, AlgHom.commutes]
  refine ⟨(AlgEquiv.ofBijective (Polynomial.aeval y) ⟨?_, ?_⟩).symm⟩
  · intro F G H
    exact pc_injective u hu s h hj
      ((comm F).symm.trans ((congrArg m H).trans (comm G)))
  · intro a
    obtain ⟨F, hF⟩ := (hk (m a)).mp (by
      change e (Polynomial.derivative (e.symm (e (Polynomial.C a)))) = 0
      simp)
    exact ⟨F, hm ((comm F).trans hF.symm)⟩

theorem cancellation_over_fixed_base {B A : Type*} [CommRing B] [IsDomain B]
    [Algebra ℚ B] [CommRing A] [Algebra B A]
    (e : Polynomial A ≃ₐ[B] MvPolynomial (Fin 2) B) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  let u := fun k : ℕ => algebraMap ℚ B ((k : ℚ) + 1)⁻¹
  have hu (k : ℕ) : u k * ((k : B) + 1) = 1 := by
    simpa [u] using congrArg (algebraMap ℚ B)
      (inv_mul_cancel₀ (show (k : ℚ) + 1 ≠ 0 by positivity))
  let m : A →ₐ[B] MvPolynomial (Fin 2) B := e.toAlgHom.comp Polynomial.CAlgHom
  letI : IsDomain A := Function.Injective.isDomain m (e.injective.comp Polynomial.C_injective)
  let D := fun f => e (Polynomial.derivative (e.symm f))
  let p := D (X 0)
  let q := D (X 1)
  let s := e Polynomial.X
  have hD (f) : D f = pv p q f := pv_cylinder e f
  have hs : p * pderiv 0 s + q * pderiv 1 s = 1 := by
    change pv p q s = 1
    rw [← hD]
    simp [D, s]
  obtain ⟨h, hx, hy, hk⟩ :=
    plane_kernel_of_div_free_slice u hu p q s (plane_cylinder_divergence e) hs
  apply pc_extract u hu e s h
  · rw [hx, hy]
    linear_combination hs
  · intro f
    change D f = 0 ↔ _
    rw [hD]
    exact hk f

#check MvPolynomial.uniqueAlgEquiv
#check MvPolynomial.finSuccEquiv



end Problem
