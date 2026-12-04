```lean
open MvPolynomial

namespace Multisection
noncomputable section

abbrev S (n : ℕ) := MvPolynomial (Fin n) ℂ

theorem two_mul_half {n : ℕ} : (2 : S n) * C ((2 : ℂ)⁻¹) = 1 := by
  have hc : (C (2 : ℂ) : S n) = 2 := by
    simpa only [Nat.cast_ofNat] using (map_natCast (C : ℂ →+* S n) 2)
  rw [← hc, ← map_mul]
  norm_num

def squareAt {n : ℕ} (i : Fin n) : S n →ₐ[ℂ] S n :=
  aeval fun j => if j = i then X j ^ 2 else X j

theorem squareAt_X {n : ℕ} (i j : Fin n) :
    squareAt i (X j) = if j = i then X j ^ 2 else X j := aeval_X _ _

set_option maxHeartbeats 2000000 in
theorem squareAt_injective {n : ℕ} (i : Fin n) : Function.Injective (squareAt i) := by
  classical
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x i) (by decide : 0 < 2)
  let y : Fin n → ℂ := Function.update x i z
  let E (v : Fin n → ℂ) : S n →ₐ[ℂ] ℂ := MvPolynomial.aeval v
  have EX (v : Fin n → ℂ) (j : Fin n) : E v (X j) = v j := aeval_X _ _
  have he : (E y).comp (squareAt i) = E x := by
    apply MvPolynomial.algHom_ext
    intro j
    change E y (squareAt i (X j)) = E x (X j)
    by_cases h : j = i
    · subst j
      rw [squareAt_X, if_pos rfl, map_pow, EX, EX]
      simpa only [y, Function.update_self] using hz
    · rw [squareAt_X, if_neg h, EX, EX]
      exact Function.update_of_ne h _ _
  have he' (r : S n) : E y (squareAt i r) = E x r := DFunLike.congr_fun he r
  change E x p = E x q
  exact (he' p).symm.trans ((congrArg (E y) hpq).trans (he' q))

theorem squareAt_normal {n : ℕ} (i : Fin n) (p : S n) :
    ∃ a b : S n, p = squareAt i a + squareAt i b * X i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, by simp [show squareAt i (C c) = C c from (squareAt i).commutes c]⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, b, rfl⟩ := hp
    by_cases h : j = i
    · subst j
      exact ⟨b * X i, a, by simp [squareAt_X]; ring⟩
    · exact ⟨a * X j, b * X j, by simp [squareAt_X, h]; ring⟩

theorem fixed_iff_square {n : ℕ} (i : Fin n) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j = i then -X j else X j) (p : S n) :
    s p = p ↔ p ∈ (squareAt i).range := by
  have he : s.comp (squareAt i) = squareAt i := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [AlgHom.comp_apply, squareAt_X, h, hs]
  have hfix (a : S n) : s (squareAt i a) = squareAt i a := DFunLike.congr_fun he a
  constructor
  · intro h
    obtain ⟨a, b, hp⟩ := squareAt_normal i p
    rw [hp, map_add, map_mul, hfix, hfix, hs, if_pos rfl] at h
    have hh := add_left_cancel h
    have hz : (2 : S n) * (squareAt i b * X i) = 0 := by linear_combination -hh
    have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨a, ?_⟩
    change squareAt i a = p
    rw [hp, hz', add_zero]
  · rintro ⟨a, rfl⟩
    exact hfix a

theorem difference_ideal {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (t : S n) (s : S n →ₐ[ℂ] S n)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (hsc : ∀ a, s (c a) = c a) (hst : s t = -t) :
    Ideal.span (Set.range fun p => s p - p) = Ideal.span ({t} : Set (S n)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    obtain ⟨a,b,h⟩ := hn p
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-(c b + c b), ?_⟩
    rw [h, map_add, map_mul, hsc, hsc, hst]
    ring
  · apply Ideal.span_le.mpr
    intro x hx
    have hxt : x = t := hx
    let u : S n := C ((2 : ℂ)⁻¹)
    have hu : (2 : S n) * u = 1 := two_mul_half
    have hsu : s u = u := s.commutes _
    apply Ideal.subset_span
    refine ⟨-(u*t), ?_⟩
    change s (-(u*t)) - -(u*t) = x
    rw [hxt, map_neg, map_mul, hsu, hst]
    linear_combination t * hu

theorem unique_negative {n : ℕ} (N : Finset (Fin n)) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j)
    (t : S n) (ht : s t = -t) (hd : ∀ j ∈ N, t ∣ X j) :
    ∀ i ∈ N, ∀ j ∈ N, j = i := by
  have he : (aeval (0 : Fin n → ℂ)).comp s = aeval (0 : Fin n → ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j ∈ N <;> simp [AlgHom.comp_apply, hs, h]
  have h0 := DFunLike.congr_fun he t
  change aeval (0 : Fin n → ℂ) (s t) = aeval (0 : Fin n → ℂ) t at h0
  rw [ht, map_neg] at h0
  have ht0 : aeval (0 : Fin n → ℂ) t = 0 := by linear_combination -h0 / 2
  let L := fun (k : Fin n) (p : S n) => aeval (0 : Fin n → ℂ) (pderiv k p)
  have hL (k : Fin n) (p : S n) :
      L k (t * p) = (aeval (0 : Fin n → ℂ) p) * L k t := by
    simp only [L, Derivation.leibniz, smul_eq_mul, map_add, map_mul, ht0, zero_mul,
      zero_add]
  have hX (k l : Fin n) : L k (X l) = if l = k then 1 else 0 := by
    by_cases h : l = k <;> simp [L, pderiv_X, h]
  intro i hi j hj
  by_contra hji
  obtain ⟨b, hb⟩ := hd i hi
  obtain ⟨c, hc⟩ := hd j hj
  have h₁ := congrArg (L i) hb
  have h₂ := congrArg (L j) hb
  have h₃ := congrArg (L j) hc
  rw [hX, if_pos rfl, hL] at h₁ h₃
  rw [hX, if_neg (Ne.symm hji), hL] at h₂
  rcases mul_eq_zero.mp h₂.symm with hb0 | htj
  · simp [hb0] at h₁
  · simp [htj] at h₃

theorem diagonal_descent {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (hc : Function.Injective c)
    (t : S n) (ht : t ≠ 0)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (s : S n →ₐ[ℂ] S n) (hsc : ∀ a, s (c a) = c a) (hst : s t = -t)
    (N : Finset (Fin n)) (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  have h2 : (2 : S n) ≠ 0 := by norm_num
  have hfix (p : S n) : s p = p ↔ p ∈ c.range := by
    constructor
    · obtain ⟨a, b, rfl⟩ := hn p
      intro h
      rw [map_add, map_mul, hsc, hsc, hst] at h
      have hh : (2 : S n) * (c b * t) = 0 := by linear_combination -h
      have hz := (mul_eq_zero.mp hh).resolve_left h2
      refine ⟨a, ?_⟩
      change c a = c a + c b * t
      rw [hz, add_zero]
    · rintro ⟨a, rfl⟩
      exact hsc a
  have hd (j : Fin n) (hj : j ∈ N) : t ∣ X j := by
    obtain ⟨a, b, hab⟩ := hn (X j)
    have h := hs j
    rw [if_pos hj, hab, map_add, map_mul, hsc, hsc, hst] at h
    have hh : (2 : S n) * c a = 0 := by linear_combination h
    have hz := (mul_eq_zero.mp hh).resolve_left h2
    exact ⟨c b, by rw [hab, hz, zero_add, mul_comm]⟩
  obtain ⟨i, hi⟩ : ∃ j, j ∈ N := by
    by_contra hem
    have hh (j : Fin n) : j ∉ N := fun hj => hem ⟨j,hj⟩
    have he : s = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [hs, hh]
    have hn' : t = -t := by simpa [he] using hst
    have hz : (2 : S n) * t = 0 := by linear_combination hn'
    exact ht ((mul_eq_zero.mp hz).resolve_left h2)
  have hsingle (j : Fin n) : j ∈ N ↔ j = i :=
    ⟨unique_negative N s hs t hst hd i hi j, by rintro rfl; exact hi⟩
  have hsq := fixed_iff_square i s (fun j => by simpa only [hsingle j] using hs j)
  have hr : c.range = (squareAt i).range := by
    ext p
    exact (hfix p).symm.trans (hsq p)
  exact ⟨(AlgEquiv.ofInjective c hc).trans ((Subalgebra.equivOfEq _ _ hr).trans
    (AlgEquiv.ofInjective _ (squareAt_injective i)).symm)⟩

theorem noetherian_hopf {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : R →+* R) (hs : Function.Surjective F) : Function.Injective F := by
  let G : ℕ → (R →+* R) := Nat.rec (RingHom.id R) (fun _ g => F.comp g)
  have hsur (k : ℕ) : Function.Surjective (G k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hs.comp ih
  let K := fun k => RingHom.ker (G k)
  obtain ⟨_, ⟨k, rfl⟩, hm⟩ := (inferInstance : WellFoundedGT (Ideal R)).has_min
    (Set.range K) ⟨K 0, 0, rfl⟩
  have hle : K k ≤ K (k+1) := by
    intro p hp
    change G k p = 0 at hp
    change F (G k p) = 0
    rw [hp, map_zero]
  have heq : K k = K (k+1) :=
    (lt_or_eq_of_le hle).resolve_left (hm _ ⟨k+1,rfl⟩)
  intro x y hxy
  obtain ⟨p,hp⟩ := hsur k (x-y)
  have hmem : p ∈ K (k+1) := by
    change F (G k p) = 0
    rw [hp, map_sub, hxy, sub_self]
  rw [← heq] at hmem
  change G k p = 0 at hmem
  exact sub_eq_zero.mp (hp.symm.trans hmem)

def earlier {n : ℕ} (i : Fin n) : Subalgebra ℂ (S n) :=
  Algebra.adjoin ℂ ((fun j : Fin n => (X j : S n)) '' {j | j < i})

theorem triangular_surjective {n : ℕ} (F : S n →ₐ[ℂ] S n)
    (h : ∀ i, F (X i) - X i ∈ earlier i) : Function.Surjective F := by
  have hx (i : Fin n) : X i ∈ F.range := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hs : earlier i ≤ F.range := by
        apply Algebra.adjoin_le
        rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      have hi := F.range.sub_mem (show F (X i) ∈ F.range from ⟨_, rfl⟩) (hs (h i))
      simpa only [sub_sub_cancel] using hi
  intro p
  change p ∈ F.range
  induction p using MvPolynomial.induction_on with
  | C c => exact F.range.algebraMap_mem c
  | add p q hp hq => exact F.range.add_mem hp hq
  | mul_X p i hp => exact F.range.mul_mem hp (hx i)

theorem triangular_eigenchart {n : ℕ} (s : S n →ₐ[ℂ] S n) (hss : ∀ p, s (s p) = p)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (X i) + X i else s (X i) - X i) ∈ earlier i) :
    ∃ E : S n ≃ₐ[ℂ] S n, ∀ i, s (E (X i)) = if i ∈ N then -E (X i) else E (X i) := by
  let u : S n := C ((2 : ℂ)⁻¹)
  have hu : (2 : S n) * u = 1 := two_mul_half
  have hsu : s u = u := s.commutes _
  let F : S n →ₐ[ℂ] S n := aeval fun i =>
    u * (if i ∈ N then X i - s (X i) else X i + s (X i))
  have FX (i : Fin n) : F (X i) =
      u * (if i ∈ N then X i - s (X i) else X i + s (X i)) := aeval_X _ _
  have hsur : Function.Surjective F := by
    apply triangular_surjective
    intro i
    have hum : u ∈ earlier i := (earlier i).algebraMap_mem _
    by_cases hi : i ∈ N
    · have hq : s (X i) + X i ∈ earlier i := by simpa only [if_pos hi] using htri i
      have he : F (X i) - X i = -(u * (s (X i) + X i)) := by
        rw [FX, if_pos hi]
        linear_combination X i * hu
      rw [he]
      exact (earlier i).neg_mem ((earlier i).mul_mem hum hq)
    · have hq : s (X i) - X i ∈ earlier i := by simpa only [if_neg hi] using htri i
      have he : F (X i) - X i = u * (s (X i) - X i) := by
        rw [FX, if_neg hi]
        linear_combination X i * hu
      rw [he]
      exact (earlier i).mul_mem hum hq
  refine ⟨AlgEquiv.ofBijective F ⟨noetherian_hopf F.toRingHom hsur, hsur⟩, ?_⟩
  intro i
  change s (F (X i)) = if i ∈ N then -F (X i) else F (X i)
  by_cases hi : i ∈ N
  · simp only [FX, if_pos hi, map_mul, map_sub, hsu, hss]
    ring
  · simp only [FX, if_neg hi, map_mul, map_add, hsu, hss]
    ring

theorem triangular_descent {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (hc : Function.Injective c)
    (t : S n) (ht : t ≠ 0)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (s : S n →ₐ[ℂ] S n) (hsc : ∀ a, s (c a) = c a) (hst : s t = -t)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (X i) + X i else s (X i) - X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  have hss (p : S n) : s (s p) = p := by
    obtain ⟨a,b,rfl⟩ := hn p
    simp only [map_add, map_mul, hsc, hst, map_neg, neg_neg]
  obtain ⟨E,hE⟩ := triangular_eigenchart s hss N htri
  let c' := E.symm.toAlgHom.comp c
  let s' := E.symm.toAlgHom.comp (s.comp E.toAlgHom)
  apply diagonal_descent c' (E.symm.injective.comp hc) (E.symm t) ?_ ?_ s' ?_ ?_ N ?_
  · intro hz
    exact ht (E.symm.injective (hz.trans (map_zero E.symm).symm))
  · intro p
    obtain ⟨a,b,h⟩ := hn (E p)
    refine ⟨a,b,?_⟩
    change p = E.symm (c a) + E.symm (c b) * E.symm t
    simpa only [map_add, map_mul, AlgEquiv.symm_apply_apply] using congrArg E.symm h
  · intro a
    change E.symm (s (E (E.symm (c a)))) = E.symm (c a)
    rw [E.apply_symm_apply, hsc]
  · change E.symm (s (E (E.symm t))) = -E.symm t
    rw [E.apply_symm_apply, hst, map_neg]
  · intro j
    change E.symm (s (E (X j))) = _
    by_cases hj : j ∈ N <;> simp [hE, hj]

def project {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) : Polynomial A →ₐ[ℂ] S n :=
  (qc_cc (S n)).comp E.toAlgHom

open Polynomial in
theorem cancellation_of_triangular_quadratic_multisection
    {n : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X)
    (s : S n →ₐ[ℂ] S n)
    (hsc : ∀ a : A, s (project E (Polynomial.C a)) = project E (Polynomial.C a))
    (hst : s (project E Polynomial.X) = -project E Polynomial.X)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then s (MvPolynomial.X i) + MvPolynomial.X i
      else s (MvPolynomial.X i) - MvPolynomial.X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  let H : Polynomial A := Polynomial.X ^ 2 + Polynomial.C d
  let k := project E
  let c : A →ₐ[ℂ] S n := k.comp Polynomial.CAlgHom
  let t : S n := k Polynomial.X
  have degH : H.natDegree = 2 := by
    have h := Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (p := (Polynomial.X : Polynomial A) ^ 2) (q := Polynomial.C d) (by simp)
    simpa [H] using h
  have H0 : H ≠ 0 := by rintro h; simp [h] at degH
  have hker (p : Polynomial A) (hp : k p = 0) : H ∣ p := by
    have h := Polynomial.X_dvd_sub_C (p := E p)
    change (E p).coeff 0 = 0 at hp
    rw [hp, map_zero, sub_zero] at h
    obtain ⟨r, hr⟩ := h
    refine ⟨E.symm r, E.injective ?_⟩
    rw [map_mul, show E H = Polynomial.X from hH, E.apply_symm_apply, hr]
  have small (p : Polynomial A) (hp : k p = 0) (hl : p.natDegree < 2) : p = 0 := by
    by_contra hp0
    obtain ⟨r, hr⟩ := hker p hp
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hp0
    have h := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul H0 hr0, degH] at h
    omega
  have hc : Function.Injective c := by
    intro a b hab
    have hh : k (Polynomial.C (a-b)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    have hz := small _ hh (by simp)
    exact sub_eq_zero.mp (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
  have ht : t ≠ 0 := by
    intro hz
    exact Polynomial.X_ne_zero (small _ hz (by simp))
  have rel : t*t = -c d := by
    have hh : k H = 0 := by
      change qc_cc _ (E H) = 0
      rw [show E H = Polynomial.X from hH]
      exact Polynomial.coeff_X_zero
    change k (Polynomial.X ^ 2 + Polynomial.C d) = 0 at hh
    simp only [map_add, map_pow] at hh
    change k Polynomial.X * k Polynomial.X = - k (Polynomial.C d)
    linear_combination hh
  have normal (p : Polynomial A) : ∃ a b : A, k p = c a + c b * t := by
    have step (p : Polynomial A) (hp : ∃ a b : A, k p = c a + c b * t) :
        ∃ a b : A, k (p * Polynomial.X) = c a + c b * t := by
      obtain ⟨a,b,h⟩ := hp
      refine ⟨-(b*d),a,?_⟩
      rw [map_mul, h]
      change (c a + c b * t) * t = c (-(b*d)) + c a * t
      rw [add_mul, mul_assoc, rel, map_neg, map_mul, mul_neg, add_comm]
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,0,by simp [c]⟩
    | add p q hp hq =>
      obtain ⟨a,b,h⟩ := hp
      obtain ⟨a',b',h'⟩ := hq
      exact ⟨a+a', b+b', by rw [map_add, h, h', map_add, map_add]; ring⟩
    | monomial n a ih => simpa only [pow_succ, ← mul_assoc] using step _ ih
  apply triangular_descent c hc t ht ?_ s hsc hst N htri
  intro p
  have hh : k (E.symm (Polynomial.C p)) = p := by
    change qc_cc _ (E (E.symm (Polynomial.C p))) = p
    rw [E.apply_symm_apply]
    exact Polynomial.coeff_C_zero
  rw [← hh]
  exact normal _

def reflectX {A : Type} [CommRing A] [Algebra ℂ A] : Polynomial A →ₐ[ℂ] Polynomial A :=
  Polynomial.eval₂AlgHom Polynomial.CAlgHom (-Polynomial.X) (fun _ => Commute.all _ _)

theorem reflectX_C {A : Type} [CommRing A] [Algebra ℂ A] (a : A) :
    reflectX (Polynomial.C a) = Polynomial.C a := by
  simp [reflectX, Polynomial.eval₂AlgHom_apply]

theorem reflectX_X {A : Type} [CommRing A] [Algebra ℂ A] :
    reflectX (Polynomial.X : Polynomial A) = -Polynomial.X := by
  simp [reflectX, Polynomial.eval₂AlgHom_apply]

def deck {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) : S n →ₐ[ℂ] S n :=
  ((((project E).comp reflectX).comp E.symm.toAlgHom).comp Polynomial.CAlgHom)

theorem deck_project {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X) (p : Polynomial A) :
    deck E (project E p) = project E (reflectX p) := by
  let F := ((project E).comp reflectX).comp E.symm.toAlgHom
  have hflip : reflectX (Polynomial.X ^ 2 + Polynomial.C d) =
      Polynomial.X ^ 2 + Polynomial.C d := by
    rw [map_add, map_pow, reflectX_X, reflectX_C] <;> ring
  have hF : F Polynomial.X = 0 := by
    change project E (reflectX (E.symm Polynomial.X)) = 0
    rw [← hH, E.symm_apply_apply, hflip]
    change qc_cc _ (E (Polynomial.X ^ 2 + Polynomial.C d)) = 0
    rw [hH]
    exact Polynomial.coeff_X_zero
  change F (Polynomial.C (qc_cc _ (E p))) = project E (reflectX p)
  rw [qc_drop F hF]
  change project E (reflectX (E.symm (E p))) = project E (reflectX p)
  rw [E.symm_apply_apply]

theorem cancellation_from_multisection_chart
    {n : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (E : Polynomial A ≃ₐ[ℂ] Polynomial (S n)) (d : A)
    (hH : E (Polynomial.X ^ 2 + Polynomial.C d) = Polynomial.X)
    (N : Finset (Fin n))
    (htri : ∀ i, (if i ∈ N then deck E (X i) + X i
      else deck E (X i) - X i) ∈ earlier i) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  apply cancellation_of_triangular_quadratic_multisection E d hH (deck E) ?_ ?_ N htri
  · intro a
    rw [deck_project E d hH, reflectX_C]
  · rw [deck_project E d hH, reflectX_X, map_neg]

end
end Multisection
```
