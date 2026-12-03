import Mathlib

namespace Problem

def P : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A →
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) →
      Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)


set_option maxHeartbeats 2400000

private def packWeight {m : ℕ} (N : ℕ) (f : Fin m → ℕ) : ℕ :=
  ∑ i, N ^ i.val * f i

private theorem packWeight_succ {m N : ℕ} (f : Fin (m + 1) → ℕ) :
    packWeight N f = f 0 + N * packWeight N (fun i => f i.succ) := by
  unfold packWeight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem packWeight_inj {m N : ℕ} (hN : 0 < N) (f g : Fin m → ℕ)
    (hf : ∀ i, f i < N) (hg : ∀ i, g i < N)
    (he : packWeight N f = packWeight N g) : f = g := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [packWeight_succ, packWeight_succ] at he
    have hh := congrArg (fun k => k % N) he
    have hd := congrArg (fun k => k / N) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0),
      Nat.mod_eq_of_lt (hg 0)] at hh
    simp only [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (hf 0),
      Nat.div_eq_of_lt (hg 0), zero_add] at hd
    have ht := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) hd
    funext i
    exact Fin.cases hh (fun j => congrFun ht j) i

private noncomputable def orbitMap {m : ℕ} (N : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.X ^ (N ^ i.val))

private theorem orbitMap_monomial {m N : ℕ} (v : Fin m →₀ ℕ) (c : ℂ) :
    orbitMap N (MvPolynomial.monomial v c) =
      Polynomial.C c * Polynomial.X ^ packWeight N v := by
  rw [orbitMap, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [← pow_mul]
  congr 1
  exact Finset.prod_pow_eq_pow_sum Finset.univ
    (fun i : Fin m => N ^ i.val * v i) (Polynomial.X : Polynomial ℂ)

private theorem orbit_digit_lt {m N : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.totalDegree < N) {v : Fin m →₀ ℕ} (hv : v ∈ p.support) (i : Fin m) :
    v i < N :=
  lt_of_le_of_lt ((MvPolynomial.le_degreeOf_of_mem_support i hv).trans
    (MvPolynomial.degreeOf_le_totalDegree p i)) hp

private theorem orbitMap_coeff {m N : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (hp : p.totalDegree < N) (v : Fin m →₀ ℕ) (hv : v ∈ p.support) :
    (orbitMap N p).coeff (packWeight N v) = MvPolynomial.coeff v p := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hp
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [orbitMap_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b hb hne
    have hh : packWeight N v ≠ packWeight N b := by
      intro he
      apply hne
      ext i
      exact congrFun (packWeight_inj hN _ _ (orbit_digit_lt hp hb)
        (orbit_digit_lt hp hv) he.symm) i
    simp [hh]
  · intro h
    exact (h hv).elim

private theorem constant_of_low_orbit {m N : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.totalDegree < N) {c : ℂ} (hc : orbitMap N p = Polynomial.C c) :
    p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hp
  apply MvPolynomial.ext
  intro v
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst v
    rfl
  · by_contra hn
    have hv := MvPolynomial.mem_support_iff.mpr hn
    have hw : packWeight N v ≠ 0 := by
      intro hz
      have he : packWeight N v = packWeight N (fun _ : Fin m => 0) := by
        simpa [packWeight] using hz
      have hd := packWeight_inj hN _ _ (orbit_digit_lt hp hv) (fun _ => hN) he
      apply h
      ext i
      exact (congrFun hd i).symm
    have hu := orbitMap_coeff p hp v hv
    rw [hc, Polynomial.coeff_C] at hu
    exact hn (by simpa [hw, Ne.symm hw] using hu.symm)

local notation "R₄" => MvPolynomial (Fin 4) ℂ
local notation "R₃" => MvPolynomial (Fin 3) ℂ

private noncomputable def sliceChart (N : ℕ) : R₄ ≃ₐ[ℂ] R₄ := by
  let x : Fin 4 → R₄ := MvPolynomial.X
  let a := x 1 + x 0 ^ N
  let b := x 2 + a ^ N
  let f : R₄ →ₐ[ℂ] R₄ :=
    MvPolynomial.aeval ![x 0, x 1 - x 0 ^ N, x 2 - x 1 ^ N, x 3 - x 2 ^ N]
  let g : R₄ →ₐ[ℂ] R₄ :=
    MvPolynomial.aeval ![x 0, a, b, x 3 + b ^ N]
  apply AlgEquiv.ofAlgHom f g <;> apply MvPolynomial.algHom_ext <;> intro i <;>
    fin_cases i <;> simp [f, g, a, b, x]

private noncomputable def atOrigin : R₃ →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun _ => (0 : ℂ))

private theorem orbit_after_chart (N : ℕ) :
    (orbitMap N).comp (sliceChart N).toAlgHom =
      (Polynomial.mapAlgHom atOrigin).comp (MvPolynomial.finSuccEquiv ℂ 3).toAlgHom := by
  have h1 : MvPolynomial.finSuccEquiv ℂ 3 (MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have h2 : MvPolynomial.finSuccEquiv ℂ 3 (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ (j := 1)
  have h3 : MvPolynomial.finSuccEquiv ℂ 3 (MvPolynomial.X 3) =
      Polynomial.C (MvPolynomial.X 2) := MvPolynomial.finSuccEquiv_X_succ (j := 2)
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [orbitMap, sliceChart, AlgEquiv.ofAlgHom_apply, atOrigin, h1, h2, h3,
      MvPolynomial.finSuccEquiv_X_zero, pow_succ, pow_mul]

private noncomputable def conjD {A S : Type} [CommRing A] [CommRing S]
    [Algebra ℂ A] [Algebra ℂ S] (e : A ≃ₐ[ℂ] Polynomial S) : Derivation ℂ A A :=
  Derivation.mk' (e.symm.toLinearEquiv.toLinearMap.comp
    (((Polynomial.derivative (R := S)).restrictScalars ℂ).comp e.toLinearEquiv.toLinearMap)) (by
      intro a b
      change e.symm (Polynomial.derivative (e (a * b))) =
        a * e.symm (Polynomial.derivative (e b)) + b * e.symm (Polynomial.derivative (e a))
      simp only [map_mul, Polynomial.derivative_mul, map_add, AlgEquiv.symm_apply_apply]
      ring)

private theorem chart_coordinate_degree {N : ℕ} (hN : 1 ≤ N) :
    (sliceChart N (MvPolynomial.X 1)).totalDegree ≤ N := by
  have he : sliceChart N (MvPolynomial.X 1) =
      (MvPolynomial.X 1 - MvPolynomial.X 0 ^ N : R₄) := by
    simp [sliceChart, AlgEquiv.ofAlgHom_apply]
  rw [he]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · simpa using hN
  · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

private theorem chart_coordinate_ne_constant (e : R₄ ≃ₐ[ℂ] R₄) (c : ℂ) :
    e (MvPolynomial.X 1) ≠ MvPolynomial.C c := by
  intro h
  have hc : e (MvPolynomial.C c) = MvPolynomial.C c := e.commutes c
  have hh := e.injective (h.trans hc.symm)
  simpa using congrArg MvPolynomial.totalDegree hh

private theorem sharp_for_chart {N : ℕ}
    (e : R₄ ≃ₐ[ℂ] R₄) (g : R₄ ≃ₐ[ℂ] Polynomial R₃)
    (hO : (orbitMap N).comp e.toAlgHom = (Polynomial.mapAlgHom atOrigin).comp g.toAlgHom)
    (h0 : e (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hx : g (MvPolynomial.X 0) = Polynomial.X)
    (h1 : g (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0))
    (hdeg : (e (MvPolynomial.X 1)).totalDegree ≤ N) :
    ∃ D : Derivation ℂ R₄ R₄,
      (∀ p, ∃ k : ℕ, (⇑D)^[k] p = 0) ∧
      D (MvPolynomial.X 0) = 1 ∧
      D (e (MvPolynomial.X 1)) = 0 ∧
      (e (MvPolynomial.X 1)).totalDegree = N ∧
      ∀ p : R₄, D p = 0 → p.totalDegree < N → p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  let E := e.symm.trans g
  let D := conjD E
  have hD (q : R₄) : D q = E.symm (Polynomial.derivative (E q)) := rfl
  have hcancel (q : R₄) : E (e q) = g q :=
    congrArg (fun a : R₄ => g a) (e.symm_apply_apply q)
  have hEx : E (MvPolynomial.X 0) = Polynomial.X :=
    (congrArg (fun a : R₄ => E a) h0.symm).trans ((hcancel _).trans hx)
  have hi : D (e (MvPolynomial.X 1)) = 0 := by
    rw [hD, hcancel, h1, Polynomial.derivative_C, map_zero]
  have horb (p : R₄) : orbitMap N p = Polynomial.mapAlgHom atOrigin (E p) := by
    have h := DFunLike.congr_fun hO (e.symm p)
    change orbitMap N (e (e.symm p)) = Polynomial.mapAlgHom atOrigin (g (e.symm p)) at h
    rw [e.apply_symm_apply] at h
    exact h
  have hl (p : R₄) (hp : D p = 0) (hd : p.totalDegree < N) :
      p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    have hz : Polynomial.derivative (E p) = 0 := by
      simpa only [hD, AlgEquiv.apply_symm_apply, map_zero] using congrArg (⇑E) hp
    have hc := Polynomial.eq_C_of_derivative_eq_zero hz
    have hov : orbitMap N p = Polynomial.C (atOrigin ((E p).coeff 0)) := by
      rw [horb]
      conv_lhs => rw [hc]
      simp
    exact constant_of_low_orbit hd hov
  have hmin : N ≤ (e (MvPolynomial.X 1)).totalDegree :=
    le_of_not_gt fun h => chart_coordinate_ne_constant e _ (hl _ hi h)
  refine ⟨D, ?_, ?_, hi, le_antisymm hdeg hmin, hl⟩
  · have hs : Function.Semiconj E D Polynomial.derivative := by
      intro q
      simp only [hD, AlgEquiv.apply_symm_apply]
    intro p
    refine ⟨(E p).natDegree + 1, E.injective ?_⟩
    rw [hs.iterate_right _ p, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]
  · rw [hD, hEx]
    simp

theorem sharp_invariant_coordinate_search (N : ℕ) (hN : 2 ≤ N) :
    ∃ (D : Derivation ℂ R₄ R₄) (e : R₄ ≃ₐ[ℂ] R₄),
      (∀ p, ∃ k : ℕ, (⇑D)^[k] p = 0) ∧
      D (MvPolynomial.X 0) = 1 ∧
      D (e (MvPolynomial.X 1)) = 0 ∧
      (e (MvPolynomial.X 1)).totalDegree = N ∧
      ∀ p : R₄, D p = 0 → p.totalDegree < N → p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  obtain ⟨D, hD⟩ := sharp_for_chart (N := N) (sliceChart N) (MvPolynomial.finSuccEquiv ℂ 3)
    (orbit_after_chart N) (by simp [sliceChart, AlgEquiv.ofAlgHom_apply])
    (MvPolynomial.finSuccEquiv_X_zero (R := ℂ) (n := 3))
    (MvPolynomial.finSuccEquiv_X_succ (R := ℂ) (n := 3) (j := 0))
    (chart_coordinate_degree (by omega))
  exact ⟨D, sliceChart N, hD⟩



end Problem
