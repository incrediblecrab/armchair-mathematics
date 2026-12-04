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

private theorem irreducible_of_clearing_prime_denominators
    {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    (i : R →+* B) (hi : Function.Injective i) (p : R) (hp : Prime p)
    (hnu : ¬ IsUnit (i p))
    (hclear : ∀ b : B, ∃ (n : ℕ) (r : R), i r = i p ^ n * b) :
    Irreducible (i p) := by
  have h0 : i p ≠ 0 := fun h => hp.ne_zero (hi (h.trans (map_zero i).symm))
  refine ⟨hnu, ?_⟩
  intro u v huv
  have aux : ∀ k n m : ℕ, n + m = k → ∀ r t : R,
      i r = i p ^ n * u → i t = i p ^ m * v → IsUnit u ∨ IsUnit v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n m hnm r t hr ht
      have he : r * t = p * p ^ (n + m) := by
        apply hi
        simp only [map_mul, map_pow, pow_add, hr, ht, huv]
        ring
      rcases hp.dvd_or_dvd (show p ∣ r * t from ⟨_, he⟩) with ⟨l, hl⟩ | ⟨l, hl⟩
      · cases n with
        | zero =>
          have hu : u = i p * i l := by simpa [hl] using hr.symm
          have h1 : 1 = i l * v := by
            apply mul_left_cancel₀ h0
            calc
              i p * 1 = i p := mul_one _
              _ = u * v := huv
              _ = i p * (i l * v) := by rw [hu, mul_assoc]
          exact Or.inr ⟨⟨v, i l, by simpa [mul_comm] using h1.symm, h1.symm⟩, rfl⟩
        | succ n =>
          have hh : i l = i p ^ n * u := by
            apply mul_left_cancel₀ h0
            simpa only [hl, map_mul, pow_succ', mul_assoc] using hr
          exact ih (n + m) (by omega) n m rfl l t hh ht
      · cases m with
        | zero =>
          have hv : v = i p * i l := by simpa [hl] using ht.symm
          have h1 : 1 = u * i l := by
            apply mul_left_cancel₀ h0
            calc
              i p * 1 = i p := mul_one _
              _ = u * v := huv
              _ = i p * (u * i l) := by rw [hv]; ring
          exact Or.inl ⟨⟨u, i l, h1.symm, by simpa [mul_comm] using h1.symm⟩, rfl⟩
        | succ m =>
          have hh : i l = i p ^ m * v := by
            apply mul_left_cancel₀ h0
            simpa only [hl, map_mul, pow_succ', mul_assoc] using ht
          exact ih (n + m) (by omega) n m rfl r l hr hh
  obtain ⟨n, r, hr⟩ := hclear u
  obtain ⟨m, t, ht⟩ := hclear v
  exact aux (n + m) n m rfl r t hr ht

/-- For a cylinder slice `p^d Y + f` in `R[Y]`, the image of the prime `p`
on the zero fiber is a unit or a prime. The cylinder need not fix `R`. -/
theorem prime_on_fiber_of_prime_power_linear_slice
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid (Polynomial R)]
    (e : Polynomial A ≃+* Polynomial R) (p f : R) (hp : Prime p) (d : ℕ)
    (hs : e Polynomial.X = Polynomial.C (p ^ d) * Polynomial.X + Polynomial.C f)
    (hnu : ¬ IsUnit (Polynomial.constantCoeff (e.symm (Polynomial.C p)))) :
    Prime (Polynomial.constantCoeff (e.symm (Polynomial.C p))) := by
  let H : Polynomial R →+* A := Polynomial.constantCoeff.comp e.symm.toRingHom
  let i : R →+* A := H.comp Polynomial.C
  change ¬ IsUnit (i p) at hnu
  change Prime (i p)
  have section_eq (a : A) : H (e (Polynomial.C a)) = a := by
    change Polynomial.constantCoeff (e.symm (e (Polynomial.C a))) = a
    rw [e.symm_apply_apply]
    exact Polynomial.coeff_C_zero
  have hH : H (e Polynomial.X) = 0 := by
    change Polynomial.constantCoeff (e.symm (e Polynomial.X)) = 0
    rw [e.symm_apply_apply]
    exact Polynomial.coeff_X_zero
  have lin : i p ^ d * H Polynomial.X = -i f := by
    rw [hs, map_add, map_mul] at hH
    change i (p ^ d) * H Polynomial.X + i f = 0 at hH
    rw [map_pow] at hH
    linear_combination hH
  have hker (r : R) (hr : i r = 0) : r = 0 := by
    let z := e.symm (Polynomial.C r)
    have hz : z.coeff 0 = 0 := hr
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hz
    have he : Polynomial.C r = e Polynomial.X * e q := by
      calc
        Polynomial.C r = e z := (e.apply_symm_apply _).symm
        _ = _ := by rw [hq, map_mul]
    by_cases hq0 : e q = 0
    · apply Polynomial.C_injective
      rw [he, hq0, mul_zero, map_zero]
    have hs1 : (e Polynomial.X).coeff 1 ≠ 0 := by
      rw [hs, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      simpa using pow_ne_zero d hp.ne_zero
    have hl := Polynomial.le_natDegree_of_ne_zero hs1
    have hnz : e Polynomial.X ≠ 0 := by
      intro hh
      simp [hh] at hs1
    have hn := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hnz hq0] at hn
    omega
  have hi : Function.Injective i := by
    intro r t h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have clearPoly (q : Polynomial R) : ∃ (n : ℕ) (r : R), i r = i p ^ n * H q := by
    induction q using Polynomial.induction_on' with
    | add q t hq ht =>
      obtain ⟨n, r, hr⟩ := hq
      obtain ⟨m, b, hb⟩ := ht
      refine ⟨n + m, p ^ m * r + p ^ n * b, ?_⟩
      simp only [map_add, map_mul, map_pow, hr, hb, pow_add]
      ring
    | monomial n r =>
      refine ⟨d * n, r * (-f) ^ n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_neg, map_pow, pow_mul]
      change i r * (-i f) ^ n = (i p ^ d) ^ n * (i r * H Polynomial.X ^ n)
      rw [← lin, mul_pow]
      ring
  have hirr := irreducible_of_clearing_prime_denominators i hi p hp hnu
    (fun b => by simpa only [section_eq] using clearPoly (e (Polynomial.C b)))
  have hip : i p ≠ 0 := fun h => hp.ne_zero (hi (h.trans (map_zero i).symm))
  have hc : Irreducible (Polynomial.C (i p)) := by
    refine ⟨?_, ?_⟩
    · intro hu
      apply hnu
      simpa using hu.map (Polynomial.constantCoeff : Polynomial A →+* A)
    · intro a b hab
      have hz : Polynomial.C (i p) ≠ (0 : Polynomial A) := by
        intro hh
        apply hip
        simpa using congrArg (fun z : Polynomial A => z.coeff 0) hh
      have ha : a ≠ 0 := by
        rintro rfl
        exact hz (by simpa using hab)
      have hb : b ≠ 0 := by
        rintro rfl
        exact hz (by simpa using hab)
      have hn := congrArg Polynomial.natDegree hab
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul ha hb] at hn
      have hconst (z : Polynomial A) (hd : z.natDegree = 0) :
          Polynomial.C (z.coeff 0) = z := by
        ext j
        cases j with
        | zero => simp
        | succ j =>
          have hj : z.coeff (j + 1) = 0 := by
            by_contra h
            have hle := Polynomial.le_natDegree_of_ne_zero h
            omega
          simp [hj]
      have ht : i p = a.coeff 0 * b.coeff 0 := by
        calc
          i p = Polynomial.constantCoeff (Polynomial.C (i p)) := by simp
          _ = Polynomial.constantCoeff a * Polynomial.constantCoeff b := by rw [hab, map_mul]
      rcases hirr.isUnit_or_isUnit ht with hu | hu
      · left
        rw [← hconst a (by omega)]
        exact hu.map Polynomial.C
      · right
        rw [← hconst b (by omega)]
        exact hu.map Polynomial.C
  have he : Irreducible (e (Polynomial.C (i p))) := by
    refine ⟨fun hu => hc.not_isUnit ?_, ?_⟩
    · simpa using hu.map e.symm
    · intro a b hab
      have hh : Polynomial.C (i p) = e.symm a * e.symm b := by
        simpa using congrArg e.symm hab
      rcases hc.isUnit_or_isUnit hh with ha | hb
      · exact Or.inl (by simpa using ha.map e)
      · exact Or.inr (by simpa using hb.map e)
  let F : A →+* Polynomial R := e.toRingHom.comp Polynomial.C
  have hF (a : A) : H (F a) = a := section_eq a
  refine ⟨hip, hnu, ?_⟩
  intro b c hbc
  have hm : F (i p) ∣ F b * F c := by simpa only [map_mul] using map_dvd F hbc
  rcases he.prime.dvd_or_dvd hm with hb | hc'
  · change F (i p) ∣ F b at hb
    exact Or.inl (by simpa only [hF] using map_dvd H hb)
  · change F (i p) ∣ F c at hc'
    exact Or.inr (by simpa only [hF] using map_dvd H hc')



end Problem
