```lean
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
```
