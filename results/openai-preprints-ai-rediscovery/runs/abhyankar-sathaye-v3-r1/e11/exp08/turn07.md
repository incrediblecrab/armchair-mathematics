```lean
open scoped Polynomial
open MvPolynomial

theorem deck_difference_principal {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin k (insert h W) = ⊤) :
    Ideal.span (Set.range fun a => g a - a) = Ideal.span {g h - h} := by
  let I := Ideal.span {g h - h}
  let q := Ideal.Quotient.mkₐ k I
  have eqmod (a : A) (ha : a ∈ Algebra.adjoin k (insert h W)) : q (g a) = q a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
      · rw [hfix a ha]
    | algebraMap c => rw [g.commutes]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    exact Ideal.Quotient.eq.mp (eqmod a (by rw [hgen]; trivial))
  · rintro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.subset_span ⟨h, rfl⟩

private theorem deck_rotation_coeff {B : Type*} [CommRing B]
    (a : B) (p : B[X]) (i : ℕ) :
    ((Polynomial.aeval (Polynomial.C a * Polynomial.X : B[X])) p).coeff i =
      p.coeff i * a ^ i := by
  let g : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.C a * Polynomial.X : B[X])
  have gC (b : B) : g (Polynomial.C b) = Polynomial.C b := g.commutes b
  have gX : g Polynomial.X = Polynomial.C a * Polynomial.X := Polynomial.aeval_X _
  change (g p).coeff i = _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial n b =>
    have e : g (Polynomial.monomial n b) = Polynomial.monomial n (b * a ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, gC, map_pow, gX, mul_pow,
        ← map_pow (Polynomial.C : B →+* B[X]), ← mul_assoc, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial]
    rw [e]
    by_cases hi : n = i
    · subst i
      simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi]

private theorem deck_collect_powers {B : Type*} [CommRing B]
    (m : ℕ) (p : B[X]) (hz : ∀ i, ¬ m ∣ i → p.coeff i = 0) :
    ∃ H : B[X], Polynomial.aeval (Polynomial.X ^ m : B[X]) H = p := by
  classical
  let f : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.X ^ m : B[X])
  have fC (b : B) : f (Polynomial.C b) = Polynomial.C b := f.commutes b
  have fX : f Polynomial.X = Polynomial.X ^ m := Polynomial.aeval_X _
  have terms (i : ℕ) : ∃ v : B[X], f v = Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    by_cases hi : m ∣ i
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨Polynomial.C (p.coeff (m * j)) * Polynomial.X ^ j, ?_⟩
      rw [map_mul, fC, map_pow, fX, pow_mul]
    · exact ⟨0, by simp only [hz i hi, map_zero, zero_mul]⟩
  choose v hv using terms
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), v i, ?_⟩
  change f _ = p
  simpa only [map_sum, hv] using p.as_sum_range_C_mul_X_pow.symm

theorem cyclic_power_basis_rigidity {B : Type*} [CommRing B] [IsDomain B]
    (m : ℕ) (ζ : B) (hζ : IsPrimitiveRoot ζ m) (hsep : IsUnit (ζ - 1))
    (h : B[X])
    (hgen : Algebra.adjoin B ({h, Polynomial.X ^ m} : Set B[X]) = ⊤) :
    ∃ (c : B) (H : B[X]), IsUnit c ∧
      h = Polynomial.C c * Polynomial.X + Polynomial.aeval (Polynomial.X ^ m : B[X]) H := by
  classical
  let g : B[X] →ₐ[B] B[X] := Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X])
  have gX : g Polynomial.X = Polynomial.C ζ * Polynomial.X := Polynomial.aeval_X _
  have gXm : g (Polynomial.X ^ m) = Polynomial.X ^ m := by
    rw [map_pow, gX, mul_pow, ← map_pow (Polynomial.C : B →+* B[X]), hζ.pow_eq_one,
      map_one, one_mul]
  have hid := deck_difference_principal g {Polynomial.X ^ m} h
    (by rintro _ ⟨⟩; exact gXm) hgen
  have mem : g Polynomial.X - Polynomial.X ∈ Ideal.span {g h - h} := by
    rw [← hid]
    exact Ideal.subset_span ⟨Polynomial.X, rfl⟩
  have hdiv : g h - h ∣ Polynomial.C (ζ - 1) * Polynomial.X := by
    simpa only [map_sub, map_one, sub_mul, one_mul, gX] using Ideal.mem_span_singleton.mp mem
  obtain ⟨u, hu⟩ : (Polynomial.C (ζ - 1) : B[X]) ∣ 1 := (hsep.map Polynomial.C).dvd
  obtain ⟨v, hv⟩ := hdiv
  have hback : Polynomial.X = (g h - h) * (v * u) := calc
    Polynomial.X = 1 * Polynomial.X := (one_mul _).symm
    _ = (Polynomial.C (ζ - 1) * Polynomial.X) * u := by rw [hu]; ring
    _ = _ := by rw [hv, mul_assoc]
  have hfront : Polynomial.X ∣ g h - h := by
    apply Polynomial.X_dvd_iff.mpr
    change (Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X]) h - h).coeff 0 = 0
    rw [Polynomial.coeff_sub, deck_rotation_coeff]
    simp
  obtain ⟨d, hd⟩ := hfront
  have hunit : IsUnit d := by
    have e : d * (v * u) = 1 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := B))
      calc
        Polynomial.X * (d * (v * u)) = Polynomial.X := by
          rw [← mul_assoc, ← hd, ← hback]
        _ = Polynomial.X * 1 := (mul_one _).symm
    exact isUnit_of_mul_isUnit_left (e.symm ▸ isUnit_one)
  obtain ⟨a, ha, hCa⟩ := Polynomial.isUnit_iff.mp hunit
  have diff : g h - h = Polynomial.monomial 1 a := by
    rw [hd, ← hCa, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_comm]
  have coef (i : ℕ) : h.coeff i * (ζ ^ i - 1) = (Polynomial.monomial 1 a).coeff i := by
    have he := congrArg (fun p : B[X] => p.coeff i) diff
    change (Polynomial.aeval (Polynomial.C ζ * Polynomial.X : B[X]) h - h).coeff i = _ at he
    simpa only [Polynomial.coeff_sub, deck_rotation_coeff, mul_sub, mul_one] using he
  have hc : IsUnit (h.coeff 1) := by
    have he : h.coeff 1 * (ζ ^ 1 - 1) = a := by simpa using coef 1
    exact isUnit_of_mul_isUnit_left (he.symm ▸ ha)
  obtain ⟨H, hH⟩ := deck_collect_powers m (h - Polynomial.monomial 1 (h.coeff 1)) (by
    intro i hi
    by_cases he : 1 = i
    · subst i
      simp
    · have eq0 : h.coeff i * (ζ ^ i - 1) = 0 := by
        simpa [Polynomial.coeff_monomial, he, Ne.symm he] using coef i
      have hh := (mul_eq_zero.mp eq0).resolve_right
        (sub_ne_zero.mpr (fun e => hi ((hζ.pow_eq_one_iff_dvd i).mp e)))
      simp [Polynomial.coeff_monomial, Ne.symm he, hh])
  refine ⟨h.coeff 1, H, hc, ?_⟩
  rw [hH, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
  abel

theorem complex_cyclic_power_basis {m : ℕ} (hm : 1 < m) (h : (ℂ[X])[X])
    (hgen : Algebra.adjoin ℂ[X] ({h, Polynomial.X ^ m} : Set ((ℂ[X])[X])) = ⊤) :
    ∃ (c : ℂ) (H : (ℂ[X])[X]), c ≠ 0 ∧
      h = Polynomial.C (Polynomial.C c) * Polynomial.X +
        Polynomial.aeval (Polynomial.X ^ m : (ℂ[X])[X]) H := by
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hn : z ≠ 1 := by
    intro he
    have hd := (hz.pow_eq_one_iff_dvd 1).mp (by simp [he])
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    omega
  have hC : IsPrimitiveRoot (Polynomial.C z : ℂ[X]) m := by
    constructor
    · rw [← map_pow, hz.pow_eq_one, map_one]
    · intro l hl
      apply (hz.pow_eq_one_iff_dvd l).mp
      apply Polynomial.C_injective (R := ℂ)
      simpa only [map_pow, map_one] using hl
  have hu : IsUnit ((Polynomial.C z : ℂ[X]) - 1) := by
    simpa only [map_sub, map_one] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (Polynomial.C : ℂ →+* ℂ[X])
  obtain ⟨c, H, hc, he⟩ := cyclic_power_basis_rigidity m _ hC hu h hgen
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hc
  exact ⟨a, H, isUnit_iff_ne_zero.mp ha, he⟩

noncomputable def deckEval {A : Type*} [CommRing A] [Algebra ℂ A]
    (H : (ℂ[X])[X]) (x y : A) : A :=
  H.eval₂ (Polynomial.aeval x : ℂ[X] →ₐ[ℂ] A).toRingHom y

theorem deckEval_map {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (H : (ℂ[X])[X]) (x y : A) :
    f (deckEval H x y) = deckEval H (f x) (f y) := by
  have he : f.comp (Polynomial.aeval x) = Polynomial.aeval (f x) := by
    apply Polynomial.algHom_ext
    change f (Polynomial.aeval x Polynomial.X) = Polynomial.aeval (f x) Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
  change f.toRingHom (H.eval₂ _ y) = _
  rw [Polynomial.hom_eval₂]
  exact congrArg (fun u : ℂ[X] →ₐ[ℂ] B => H.eval₂ u.toRingHom (f y)) he

theorem deckEval_power_chart (H : (ℂ[X])[X]) (t : (ℂ[X])[X]) :
    deckEval H (Polynomial.C (Polynomial.X : ℂ[X])) t = Polynomial.aeval t H := by
  have he : (Polynomial.aeval (Polynomial.C (Polynomial.X : ℂ[X]) : (ℂ[X])[X]) :
      ℂ[X] →ₐ[ℂ] (ℂ[X])[X]) = Polynomial.CAlgHom := by
    apply Polynomial.algHom_ext
    exact Polynomial.aeval_X _
  unfold deckEval
  rw [he]
  rfl

theorem deck_coordinate_divisor {n : ℕ} {F G : MvPolynomial (Fin n) ℂ}
    (hG : IsCoordinate n G) (hn : ¬ IsUnit F) (hdvd : F ∣ G) : IsCoordinate n F := by
  obtain ⟨φ, i, hφ⟩ := hG
  have hir : Irreducible G := hφ ▸ (MulEquiv.irreducible_iff φ).mpr
    (prime_X (R := ℂ) (i := i)).irreducible
  obtain ⟨b, hb⟩ := hdvd
  have hu := (hir.isUnit_or_isUnit hb).resolve_left hn
  obtain ⟨ha, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hu
  let a : ℂ := b.coeff 0
  have he : b = C a := totalDegree_eq_zero_iff_eq_C.mp hd
  have ha' : a ≠ 0 := isUnit_iff_ne_zero.mp ha
  obtain ⟨ψ, j, hψ⟩ := Problem.scaled_X_coordinate i (inv_ne_zero ha')
  refine ⟨ψ.trans φ, j, ?_⟩
  rw [AlgEquiv.trans_apply, hψ, map_mul, show φ (C a⁻¹) = C a⁻¹ from φ.commutes _,
    hφ, hb, he]
  calc
    C a⁻¹ * (F * C a) = (C a⁻¹ * C a) * F := by ring
    _ = F := by rw [← map_mul, inv_mul_cancel₀ ha', map_one, one_mul]

theorem deck_power_chart_coordinate {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℂ A]
    (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A) (F : MvPolynomial (Fin 3) ℂ)
    (hker : RingHom.ker q = Ideal.span {F})
    (m : ℕ) (t : A) (c : ℂ) (hc : c ≠ 0) (H : (ℂ[X])[X])
    (h1 : q (X 1) = t ^ m)
    (h2 : q (X 2) = algebraMap ℂ A c * t + deckEval H (q (X 0)) (q (X 1))) :
    IsCoordinate 3 F := by
  let R := MvPolynomial (Fin 3) ℂ
  let x : R := X 0
  let y : R := X 1
  let z : R := X 2
  let k := C c⁻¹ * (z - deckEval H x y)
  let w := y + z ^ m
  let l := C c * z + deckEval H x w
  let f : R →ₐ[ℂ] R := aeval ![x, y - k ^ m, k]
  let g : R →ₐ[ℂ] R := aeval ![x, w, l]
  have fx : f x = x := aeval_X _ _
  have fy : f y = y - k ^ m := aeval_X _ _
  have fz : f z = k := aeval_X _ _
  have gx : g x = x := aeval_X _ _
  have gy : g y = w := aeval_X _ _
  have gz : g z = l := aeval_X _ _
  have fC (a : ℂ) : f (C a) = C a := f.commutes a
  have gC (a : ℂ) : g (C a) = C a := g.commutes a
  have fw : f w = y := by
    change f (y + z ^ m) = y
    rw [map_add, map_pow, fy, fz, sub_add_cancel]
  have gk : g k = z := by
    change g (C c⁻¹ * (z - deckEval H x y)) = z
    rw [map_mul, gC, map_sub, deckEval_map, gx, gy, gz,
      show l - deckEval H x w = C c * z from add_sub_cancel_right _ _,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have fl : f l = z := by
    change f (C c * z + deckEval H x w) = z
    rw [map_add, map_mul, fC, fz, deckEval_map, fx, fw]
    dsimp only [k]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, sub_add_cancel]
  have fg : f.comp g = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg f gx).trans fx
    · exact (congrArg f gy).trans fw
    · exact (congrArg f gz).trans fl
  have gf : g.comp f = AlgHom.id ℂ R := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact (congrArg g fx).trans gx
    · change g (f y) = y
      rw [fy, map_sub, map_pow, gk, gy]
      exact add_sub_cancel_right _ _
    · exact (congrArg g fz).trans gk
  have hcoord : IsCoordinate 3 (y - k ^ m) := ⟨AlgEquiv.ofAlgHom f g fg gf, 1, fy⟩
  have hF0 : F ∈ RingHom.ker q := hker ▸ Ideal.subset_span (Set.mem_singleton F)
  change q F = 0 at hF0
  have hn : ¬ IsUnit F := by
    intro hu
    have H' := hu.map q
    rw [hF0] at H'
    exact not_isUnit_zero H'
  apply deck_coordinate_divisor hcoord hn
  apply Ideal.mem_span_singleton.mp
  rw [← hker]
  change q (y - k ^ m) = 0
  have qC (a : ℂ) : q (C a) = algebraMap ℂ A a := q.commutes a
  have qk : q k = t := by
    change q (C c⁻¹ * (z - deckEval H x y)) = t
    change q z = algebraMap ℂ A c * t + deckEval H (q x) (q y) at h2
    rw [map_mul, qC, map_sub, deckEval_map, h2, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [map_sub, map_pow, qk, show q y = t ^ m from h1, sub_self]

theorem deck_power_chart_generates (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] (ℂ[X])[X])
    (hq : Function.Surjective q) (m : ℕ)
    (hs : q (X 0) = Polynomial.C (Polynomial.X : ℂ[X]))
    (ht : q (X 1) = Polynomial.X ^ m) :
    Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X])) = ⊤ := by
  let S := Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X]))
  have hX (i : Fin 3) : q (X i) ∈ S := by
    fin_cases i
    · change q (X 0) ∈ S
      rw [hs]
      exact S.algebraMap_mem _
    · change q (X 1) ∈ S
      rw [ht]
      exact Algebra.subset_adjoin (by simp)
    · change q (X 2) ∈ S
      exact Algebra.subset_adjoin (by simp)
  have hall (p : MvPolynomial (Fin 3) ℂ) : q p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show q (C a) = Polynomial.C (Polynomial.C a) from q.commutes a]
      exact S.algebraMap_mem _
    | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
    | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hX i)
  apply top_unique
  intro v _
  obtain ⟨p, rfl⟩ := hq v
  exact hall p

theorem cyclic_projection_coordinate (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] (ℂ[X])[X])
    (hq : Function.Surjective q) (F : MvPolynomial (Fin 3) ℂ)
    (hker : RingHom.ker q = Ideal.span {F}) {m : ℕ} (hm : 1 < m)
    (hs : q (X 0) = Polynomial.C (Polynomial.X : ℂ[X]))
    (ht : q (X 1) = Polynomial.X ^ m) : IsCoordinate 3 F := by
  obtain ⟨c, H, hc, he⟩ := complex_cyclic_power_basis hm (q (X 2))
    (deck_power_chart_generates q hq m hs ht)
  apply deck_power_chart_coordinate q F hker m Polynomial.X c hc H ht
  rw [hs, ht, deckEval_power_chart]
  exact he

theorem cyclic_quotient_chart_coordinate (F : MvPolynomial (Fin 3) ℂ)
    (e : (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] (ℂ[X])[X])
    {m : ℕ} (hm : 1 < m)
    (hs : e (Ideal.Quotient.mk _ (X 0)) = Polynomial.C (Polynomial.X : ℂ[X]))
    (ht : e (Ideal.Quotient.mk _ (X 1)) = Polynomial.X ^ m) : IsCoordinate 3 F := by
  let q := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have hk : RingHom.ker q = Ideal.span {F} := by
    ext p
    change e (Ideal.Quotient.mk _ p) = 0 ↔ p ∈ Ideal.span {F}
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => e.injective (h.trans (map_zero e).symm),
      fun h => (congrArg e h).trans (map_zero e)⟩
  exact cyclic_projection_coordinate q
    (e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {F}))) F hk hm hs ht

theorem deck_principal_axes {ι : Type*} (T : Set ι) (u : MvPolynomial ι ℂ)
    (hp : Ideal.span {u} = Ideal.span (X '' T)) : T.Subsingleton := by
  classical
  have hdiv {i : ι} (hi : i ∈ T) : u ∣ X i :=
    Ideal.mem_span_singleton.mp (hp ▸ Ideal.subset_span ⟨i, hi, rfl⟩)
  let ε := MvPolynomial.eval (fun _ : ι => (0 : ℂ))
  have hk : Ideal.span {u} ≤ RingHom.ker ε := by
    rw [hp]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact MvPolynomial.eval_X i
  have hzero : ε u = 0 := hk (Ideal.subset_span (Set.mem_singleton u))
  have hnu : ¬ IsUnit u := by
    intro hu
    exact not_isUnit_zero (hzero ▸ hu.map ε)
  intro i hi j hj
  by_contra hne
  obtain ⟨b, hb⟩ := hdiv hi
  obtain ⟨d, hd⟩ := hdiv hj
  have hub := ((prime_X (R := ℂ) (i := i)).irreducible.isUnit_or_isUnit hb).resolve_left hnu
  let v := MvPolynomial.eval (fun l : ι => if l = i then (0 : ℂ) else 1)
  have vi : v (X i) = 0 := by simp [v]
  have vj : v (X j) = 1 := by simp [v, Ne.symm hne]
  have hi' := congrArg v hb
  rw [vi, map_mul] at hi'
  have hu0 := (mul_eq_zero.mp hi'.symm).resolve_right (hub.map v).ne_zero
  have hj' := congrArg v hd
  rw [vj, map_mul, hu0, zero_mul] at hj'
  exact one_ne_zero hj'

theorem deck_monogenic_eigenchart {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (g : A →ₐ[ℂ] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin ℂ (insert h W) = ⊤)
    (e : MvPolynomial ι ℂ ≃ₐ[ℂ] A) (w : ι → ℂ)
    (hw : ∀ i, g (e (X i)) = algebraMap ℂ A (w i) * e (X i)) :
    ({i | w i ≠ 1} : Set ι).Subsingleton := by
  have he : Ideal.span {g h - h} = Ideal.span ((fun i => e (X i)) '' {i | w i ≠ 1}) :=
    (deck_difference_principal g W h hfix hgen).symm.trans
      (Problem.cyclicDiff_diagonal g e.toAlgHom e.surjective w hw)
  apply deck_principal_axes _ (e.symm (g h - h))
  have hm := congrArg (Ideal.map e.symm.toAlgHom.toRingHom) he
  simpa only [Ideal.map_span, Set.image_singleton, Set.image_image,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] using hm

abbrev DeckAut := Problem.RepairPlane ≃ₐ[ℂ] Problem.RepairPlane

noncomputable def deckJacScalar (e : DeckAut) : ℂ :=
  constantCoeff (Problem.repairMinor (e (X 0)) (e (X 1)))

theorem deckJacScalar_spec (e : DeckAut) :
    Problem.repairMinor (e (X 0)) (e (X 1)) = C (deckJacScalar e) ∧
    deckJacScalar e ≠ 0 := by
  obtain ⟨a, ha, he⟩ := Problem.repair_automorphism_minor e
  simpa [deckJacScalar, he] using (show C a = (C a : Problem.RepairPlane) ∧ a ≠ 0 from ⟨rfl, ha⟩)

noncomputable def deckJacCharacter : DeckAut →* ℂ where
  toFun := deckJacScalar
  map_one' := by simp [deckJacScalar, Problem.repairMinor, MvPolynomial.pderiv_X]
  map_mul' e f := by
    have H := Problem.repair_minor_change (pderiv 0) (pderiv 1) e.toAlgHom
      (f (X 0)) (f (X 1))
    change Problem.repairMinor ((e * f) (X 0)) ((e * f) (X 1)) =
      e (Problem.repairMinor (f (X 0)) (f (X 1))) *
        Problem.repairMinor (e (X 0)) (e (X 1)) at H
    rw [(deckJacScalar_spec (e * f)).1, (deckJacScalar_spec f).1, (deckJacScalar_spec e).1,
      show e (C (deckJacScalar f)) = C (deckJacScalar f) from e.commutes _] at H
    simpa [mul_comm] using congrArg (constantCoeff (σ := Fin 2) (R := ℂ)) H

theorem deck_minor_scaled (a b : ℂ) (p q : Problem.RepairPlane) :
    Problem.repairMinor (C a * p) (C b * q) = C (a*b) * Problem.repairMinor p q := by
  simp [Problem.repairMinor, Derivation.leibniz, smul_eq_mul] <;> ring

theorem deckJacCharacter_eigenchart (g e : DeckAut) (w : Fin 2 → ℂ)
    (hw : ∀ i, g (e (X i)) = C (w i) * e (X i)) :
    deckJacCharacter g = w 0 * w 1 := by
  have H := Problem.repair_minor_change (pderiv 0) (pderiv 1) g.toAlgHom
    (e (X 0)) (e (X 1))
  change Problem.repairMinor (g (e (X 0))) (g (e (X 1))) =
    g (Problem.repairMinor (e (X 0)) (e (X 1))) *
      Problem.repairMinor (g (X 0)) (g (X 1)) at H
  rw [hw 0, hw 1, deck_minor_scaled, (deckJacScalar_spec e).1, (deckJacScalar_spec g).1,
    show g (C (deckJacScalar e)) = C (deckJacScalar e) from g.commutes _] at H
  have h : (w 0 * w 1) * deckJacScalar e = deckJacScalar e * deckJacScalar g := by
    simpa only [map_mul, constantCoeff_C] using
      congrArg (constantCoeff (σ := Fin 2) (R := ℂ)) H
  exact (mul_left_cancel₀ (deckJacScalar_spec e).2 ((mul_comm _ _).trans h)).symm

theorem deck_eigenchart_det_kernel (g e : DeckAut) (w : Fin 2 → ℂ)
    (hw : ∀ i, g (e (X i)) = C (w i) * e (X i))
    (hmoved : ({i | w i ≠ 1} : Set (Fin 2)).Subsingleton)
    (h : deckJacCharacter g = 1) : g = 1 := by
  have hp := (deckJacCharacter_eigenchart g e w hw).symm.trans h
  have h0or : w 0 = 1 ∨ w 1 = 1 := by
    by_cases h0 : w 0 = 1
    · exact Or.inl h0
    · right
      by_contra h1
      exact (by decide : (0 : Fin 2) ≠ 1) (hmoved (x := 0) h0 (y := 1) h1)
  have h01 : w 0 = 1 ∧ w 1 = 1 := by
    rcases h0or with h0 | h1
    · exact ⟨h0, by simpa only [h0, one_mul] using hp⟩
    · exact ⟨by simpa only [h1, mul_one] using hp, h1⟩
  have hall (i : Fin 2) : w i = 1 := by
    fin_cases i
    · exact h01.1
    · exact h01.2
  have he : g.toAlgHom.comp e.toAlgHom = e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (e (X i)) = e (X i)
    rw [hw, hall, map_one, one_mul]
  apply DFunLike.ext
  intro p
  obtain ⟨v, rfl⟩ := e.surjective p
  exact DFunLike.congr_fun he v

set_option maxHeartbeats 600000 in
theorem finite_monogenic_deck_cyclic {G : Type*} [Group G] [Finite G]
    (ρ : G →* DeckAut) (hρ : Function.Injective ρ)
    (W : Set Problem.RepairPlane) (h : Problem.RepairPlane)
    (hfix : ∀ a : G, ∀ b ∈ W, ρ a b = b)
    (hgen : Algebra.adjoin ℂ (insert h W) = ⊤)
    (charts : ∀ a : G, ∃ (e : DeckAut) (w : Fin 2 → ℂ),
      ∀ i, ρ a (e (X i)) = C (w i) * e (X i)) : IsCyclic G := by
  let χ := deckJacCharacter.comp ρ
  have ker (a : G) (ha : χ a = 1) : a = 1 := by
    obtain ⟨e, w, hw⟩ := charts a
    have hm := deck_monogenic_eigenchart (ρ a).toAlgHom W h (hfix a) hgen e w hw
    exact hρ ((deck_eigenchart_det_kernel (ρ a) e w hw hm ha).trans ρ.map_one.symm)
  have hinj : Function.Injective χ := by
    intro a b hab
    have hh : χ (a * b⁻¹) = 1 := by rw [map_mul, hab, ← map_mul]; simp
    calc
      a = (a * b⁻¹) * b := by simp [mul_assoc]
      _ = b := by rw [ker _ hh, one_mul]
  first
  | exact isCyclic_of_injective_ringHom χ hinj
  | exact?
```
