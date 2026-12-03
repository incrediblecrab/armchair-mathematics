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

private theorem ru_expand {m : ℕ} (g : (Fin m → ℂ) →ₗ[ℂ] ℂ) (x : Fin m → ℂ) :
    (∑ j, g (Pi.single j 1) * x j) = g x := by
  classical
  calc
    _ = ∑ j, g (Pi.single j (x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : (Pi.single j (x j) : Fin m → ℂ) = x j • Pi.single j 1 := by
        ext k
        by_cases hk : k = j
        · subst k; simp
        · simp [hk]
      rw [he, map_smul, smul_eq_mul, mul_comm]
    _ = g x := by rw [← map_sum, Finset.univ_sum_single]

private theorem ru_affine_coeff {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (L : (Fin m → ℂ) →ₗ[ℂ] ℂ) (hp : ∀ x, eval x p = eval 0 p + L x) (i : Fin m) :
    eval 0 (pderiv i p) = L (Pi.single i 1) := by
  classical
  have he : p = C (eval 0 p) + ∑ j, C (L (Pi.single j 1)) * X j := by
    apply MvPolynomial.funext
    intro x
    rw [hp x]
    simp only [map_add, map_sum, map_mul, eval_C, eval_X, ru_expand]
  rw [he]
  simp [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_ite, ite_mul]

private theorem ru_mixed {m : ℕ} (i j : Fin m) (q : MvPolynomial (Fin m) ℂ) :
    pderiv i (pderiv j q) = pderiv j (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, eq_comm] <;> ring

private theorem ru_eval {m : ℕ} (x : Fin m → ℂ) (i : Fin m) (f : Polynomial ℂ) :
    eval x (Polynomial.aeval (X i : MvPolynomial (Fin m) ℂ) f) = f.eval (x i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

private theorem ru_diff {m : ℕ} (i j : Fin m) (f : Polynomial ℂ) :
    pderiv j (Polynomial.aeval (X i : MvPolynomial (Fin m) ℂ) f) =
      pderiv j (X i) * Polynomial.aeval (X i) f.derivative := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.derivative_add, hp, hq, mul_add]
  | monomial k a =>
    induction k with
    | zero => simp [← Polynomial.C_mul_X_pow_eq_monomial]
    | succ k ih =>
      have he : Polynomial.monomial (k + 1) a = Polynomial.monomial k a * Polynomial.X := by
        simp [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ, mul_assoc]
      rw [he]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_X, map_mul, map_add,
        map_one, Polynomial.aeval_X, Derivation.leibniz, smul_eq_mul, ih]
      ring

private theorem ru_line_dichotomy (f : Polynomial ℂ) :
    (∃ a b : ℂ, ∀ z : ℂ, f.eval z = a + b * z) ∨
    (∀ a b : ℂ, ∃ z : ℂ, f.eval z = a + b * z) := by
  classical
  by_cases H : ∃ a b : ℂ, ∀ z : ℂ, f.eval z = a + b * z
  · exact Or.inl H
  refine Or.inr fun a b => ?_
  let p := f - (Polynomial.C a + Polynomial.C b * Polynomial.X)
  have hd : p.natDegree ≠ 0 := by
    intro hd
    have he := Polynomial.eq_C_of_natDegree_eq_zero hd
    have he' (z : ℂ) : p.eval z = p.coeff 0 := by
      simpa only [Polynomial.eval_C] using congrArg (Polynomial.eval z) he
    apply H
    refine ⟨p.coeff 0 + a, b, fun z => ?_⟩
    calc
      f.eval z = p.eval z + (a + b * z) := by simp [p]
      _ = _ := by rw [he']; ring
  have hp : p ≠ 0 := by intro hp; simp [hp] at hd
  have hpos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.pos_of_ne_zero hd
  obtain ⟨z, hz⟩ : ∃ z : ℂ, p.IsRoot z := by
    apply IsAlgClosed.exists_root <;>
      first | exact ne_of_gt hpos | exact hd | exact hpos | exact Nat.pos_of_ne_zero hd
  refine ⟨z, sub_eq_zero.mp ?_⟩
  simpa [p, Polynomial.IsRoot] using hz

-- A nowhere-zero symmetric affine gradient with a univariate perturbation in
-- its own coordinate direction still lies in an affine hyperplane avoiding zero.
private theorem ru_separate {m : ℕ} (i : Fin m) (b : Fin m → ℂ)
    (M : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hM : ∀ j k, M (Pi.single j 1) k = M (Pi.single k 1) j)
    (h : Polynomial ℂ)
    (hn : ∀ x : Fin m → ℂ, b + M x + h.eval (x i) • Pi.single i 1 ≠ 0) :
    ∃ g : (Fin m → ℂ) →ₗ[ℂ] ℂ,
      ∀ x : Fin m → ℂ, g (b + M x + h.eval (x i) • Pi.single i 1) = 1 := by
  classical
  let V := Fin m → ℂ
  let c : V := Pi.single i 1
  change ∀ x : V, b + M x + h.eval (x i) • c ≠ 0 at hn
  change ∃ g : V →ₗ[ℂ] ℂ, ∀ x : V, g (b + M x + h.eval (x i) • c) = 1
  rcases ru_line_dichotomy h with ⟨a, d, had⟩ | hinter
  · let B := b + a • c
    let N : V →ₗ[ℂ] V := M + d • (LinearMap.proj i : V →ₗ[ℂ] ℂ).smulRight c
    have he (x : V) : b + M x + h.eval (x i) • c = B + N x := by
      simp [B, N, had, add_smul, mul_smul, add_assoc, add_left_comm, add_comm]
    have hb : B ∉ N.range := by
      rintro ⟨x, hx⟩
      exact hn (-x) (by rw [he, map_neg, hx, add_neg_cancel])
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hb
    refine ⟨(g B)⁻¹ • g, fun x => ?_⟩
    have hz : g (N x) = 0 := hk (LinearMap.mem_range_self N x)
    rw [he]
    simp [hz, hg, smul_eq_mul]
  · let U : Submodule ℂ V := M.range ⊔ Submodule.span ℂ {c}
    have hb : b ∉ U := by
      intro hb
      obtain ⟨y, ⟨v, rfl⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp hb
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have bad (x : V) (r : ℂ) (hm : M x = -M v + r • c)
          (hh : a + r + h.eval (x i) = 0) : False := by
        apply hn x
        calc
          _ = (a + r + h.eval (x i)) • c := by
            rw [← hyz, hm]
            simp only [add_smul]
            abel
          _ = 0 := by rw [hh, zero_smul]
      by_cases hc : c ∈ M.range
      · obtain ⟨u, hu⟩ := hc
        have line (t : ℂ) (ht : a + t + h.eval (-v i + t * u i) = 0) : False := by
          apply bad (-v + t • u) t
          · rw [map_add, map_neg, map_smul, hu]
          · exact ht
        by_cases hui : u i = 0
        · apply line (-(a + h.eval (-v i)))
          simp [hui] <;> ring
        obtain ⟨z, hz⟩ := hinter (-(v i / u i) - a) (-(u i)⁻¹)
        let t := (z + v i) / u i
        have ht : -v i + t * u i = z := by
          dsimp [t]
          field_simp [hui] <;> ring
        apply line t
        rw [ht, hz]
        dsimp [t]
        field_simp [hui] <;> ring
      · obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hc
        let u : V := fun j => g (Pi.single j 1)
        have hu : M u = 0 := by
          funext j
          calc
            M u j = ∑ k, M (Pi.single k 1) j * u k :=
              (ru_expand ((LinearMap.proj j : V →ₗ[ℂ] ℂ).comp M) u).symm
            _ = ∑ k, g (Pi.single k 1) * M (Pi.single j 1) k := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hM k j]
              exact mul_comm _ _
            _ = g (M (Pi.single j 1)) := ru_expand g _
            _ = 0 := hk (LinearMap.mem_range_self M _)
        have hui : u i ≠ 0 := hg
        obtain ⟨z, hz⟩ := hinter (-a) 0
        let t := (z + v i) / u i
        apply bad (-v + t • u) 0
        · simp [hu]
        · change a + 0 + h.eval (-v i + t * u i) = 0
          have ht : -v i + t * u i = z := by
            dsimp [t]
            field_simp [hui] <;> ring
          rw [ht, hz]
          ring
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem hb
    have hm (x : V) : g (M x) = 0 :=
      hk ((show M.range ≤ U from le_sup_left) (LinearMap.mem_range_self M x))
    have hc : g c = 0 :=
      hk ((show Submodule.span ℂ {c} ≤ U from le_sup_right)
        (Submodule.subset_span (by simp : c ∈ ({c} : Set V))))
    refine ⟨(g b)⁻¹ • g, fun x => ?_⟩
    simp [hm, hc, hg, smul_eq_mul]

theorem cancellation_of_quadratic_plus_univariate_slice
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) (q : MvPolynomial (Fin (n + 1)) ℂ) (f : Polynomial ℂ)
    (hq : q.totalDegree ≤ 2)
    (hs : e Polynomial.X = q + Polynomial.aeval (X i) f) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let V := Fin (n + 1) → ℂ
  have hlin (j : Fin (n + 1)) := qc_affine (pderiv j q) (qc_pddeg q j (k := 1) hq)
  choose L hL using hlin
  let M := LinearMap.pi L
  let b : V := fun j => eval 0 (pderiv j q)
  let c : V := Pi.single i 1
  have hM (j k : Fin (n + 1)) : M (Pi.single j 1) k = M (Pi.single k 1) j := by
    change L k (Pi.single j 1) = L j (Pi.single k 1)
    rw [← ru_affine_coeff _ _ (hL k) j, ← ru_affine_coeff _ _ (hL j) k, ru_mixed j k]
  have hgrad (x : V) : (fun j => eval x (pderiv j (e Polynomial.X))) =
      b + M x + f.derivative.eval (x i) • c := by
    funext j
    change eval x (pderiv j (e Polynomial.X)) =
      b j + L j x + f.derivative.eval (x i) * c j
    rw [hs, map_add, map_add, hL j x, ru_diff, map_mul, ru_eval]
    by_cases hj : j = i
    · subst j; simp [b, c, pderiv_X]
    · simp [b, c, pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  obtain ⟨a, ha⟩ := qc_slice e
  have hn (x : V) : b + M x + f.derivative.eval (x i) • c ≠ 0 := by
    intro hz
    have hzero (j : Fin (n + 1)) : eval x (pderiv j (e Polynomial.X)) = 0 :=
      congrFun ((hgrad x).trans hz) j
    have hx := congrArg (eval x) ha
    simp [map_sum, hzero] at hx
  obtain ⟨g, hg⟩ := ru_separate i b M hM f.derivative hn
  have hv : (∑ j, C (g (Pi.single j 1)) * pderiv j (e Polynomial.X)) = 1 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, map_mul, eval_C, map_one]
    rw [ru_expand g (fun j => eval x (pderiv j (e Polynomial.X))), hgrad, hg]
  obtain ⟨E, hE⟩ := qc_rectify _ _ hv
  exact qc_descend (e.trans E) hE



end Problem
