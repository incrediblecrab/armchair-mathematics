```lean
set_option maxHeartbeats 1600000 in
theorem prime_center_of_modification_cylinder
    {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℂ R]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial R) (x p : R) (d : ℕ) (hx : Prime x)
    (hs : e Polynomial.X =
      Polynomial.C (x ^ (d + 1)) * Polynomial.X - Polynomial.C p)
    (hproper : Ideal.span ({x, p} : Set R) ≠ ⊤) :
    (Ideal.span ({x, p} : Set R)).IsPrime := by
  classical
  let H : Polynomial R →+* A := Polynomial.constantCoeff.comp e.symm.toAlgHom.toRingHom
  let J : R →+* A := H.comp Polynomial.C
  let K : A →+* Polynomial R := e.toAlgHom.toRingHom.comp Polynomial.C
  have HK (b : A) : H (K b) = b :=
    (congrArg (Polynomial.constantCoeff : Polynomial A →+* A)
      (e.symm_apply_apply (Polynomial.C b))).trans Polynomial.coeff_C_zero
  have rel : J (x ^ (d + 1)) * H Polynomial.X = J p := by
    apply sub_eq_zero.mp
    change H (Polynomial.C (x ^ (d + 1))) * H Polynomial.X - H (Polynomial.C p) = 0
    rw [← map_mul, ← map_sub, ← hs]
    exact (congrArg (Polynomial.constantCoeff : Polynomial A →+* A)
      (e.symm_apply_apply Polynomial.X)).trans Polynomial.coeff_X_zero
  have rel' : (J x) ^ (d + 1) * H Polynomial.X = J p := by
    simpa only [map_pow] using rel

  have specialize {S : Type} [CommRing S] (f : R →+* S) (y : S)
      (hy : f (x ^ (d + 1)) * y = f p) :
      ∃ g : A →+* S, ∀ r, g (J r) = f r := by
    let F : Polynomial R →+* S := Polynomial.eval₂RingHom f y
    have FC (r : R) : F (Polynomial.C r) = f r := by simp [F]
    have FX : F Polynomial.X = y := by simp [F]
    let G := F.comp e.toAlgHom.toRingHom
    have hw : G Polynomial.X = 0 := by
      change F (e Polynomial.X) = 0
      rw [hs, map_sub, map_mul, FC, FC, FX, hy, sub_self]
    refine ⟨G.comp Polynomial.C, fun r => ?_⟩
    obtain ⟨t, ht⟩ := Polynomial.X_dvd_sub_C (p := e.symm (Polynomial.C r))
    have he := congrArg G ht
    change G (e.symm (Polynomial.C r) - Polynomial.C (J r)) =
      G (Polynomial.X * t) at he
    rw [map_sub, map_mul, hw, zero_mul, sub_eq_zero] at he
    change G (Polynomial.C (J r)) = f r
    rw [← he]
    change F (e (e.symm (Polynomial.C r))) = f r
    rw [e.apply_symm_apply, FC]

  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hfx : f (x ^ (d + 1)) ≠ 0 := fun h =>
    pow_ne_zero _ hx.ne_zero (hf (h.trans (map_zero f).symm))
  obtain ⟨g, hg⟩ := specialize f (f p / f (x ^ (d + 1))) (by
    field_simp [hfx] <;> ring)
  have hJ : Function.Injective J := by
    intro r s hrs
    apply hf
    rw [← hg r, ← hg s, hrs]
  have hJx : J x ≠ 0 := fun h => hx.ne_zero (hJ (h.trans (map_zero J).symm))

  let I := Ideal.span ({x, p} : Set R)
  let k := Ideal.Quotient.mk I
  have kx : k x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have kp : k p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  obtain ⟨g₀, hg₀⟩ := specialize k 0 (by rw [mul_zero, kp])
  have divmem {r : R} (h : J x ∣ J r) : r ∈ I := by
    obtain ⟨v, hv⟩ := h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change k r = 0
    rw [← hg₀ r, hv, map_mul, hg₀, kx, zero_mul]
  have memdiv {r : R} (h : r ∈ I) : J x ∣ J r := by
    have hle : I ≤ Ideal.comap J (Ideal.span {J x}) := by
      apply Ideal.span_le.mpr
      intro t ht
      rcases (show t = x ∨ t = p by simpa using ht) with htx | htp
      · subst t
        change J x ∈ Ideal.span {J x}
        exact Ideal.subset_span (by simp)
      · subst t
        change J p ∈ Ideal.span {J x}
        apply Ideal.mem_span_singleton.mpr
        exact ⟨(J x) ^ d * H Polynomial.X, by rw [← rel', pow_succ', mul_assoc]⟩
    exact Ideal.mem_span_singleton.mp (hle h)
  have hnu : ¬ IsUnit (J x) := by
    intro hu
    have h₁ : (1 : R) ∈ I := divmem (by rw [map_one]; exact hu.dvd)
    apply hproper
    apply top_unique
    intro r _
    simpa using I.mul_mem_left r h₁

  have clearDen (b : A) : ∃ n : ℕ, ∃ r : R, (J x) ^ n * b = J r := by
    have allPoly (q : Polynomial R) : ∃ n : ℕ, ∃ r : R, (J x) ^ n * H q = J r := by
      induction q using Polynomial.induction_on' with
      | add q t hq ht =>
        obtain ⟨n, r, hr⟩ := hq
        obtain ⟨m, s, ht'⟩ := ht
        refine ⟨n + m, x ^ m * r + x ^ n * s, ?_⟩
        rw [map_add H, map_add J, map_mul J, map_mul J, map_pow J, map_pow J,
          ← hr, ← ht', pow_add]
        ring
      | monomial n r =>
        refine ⟨(d + 1) * n, r * p ^ n, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul H, map_pow H, map_mul J,
          map_pow J, pow_mul]
        change ((J x) ^ (d + 1)) ^ n * (J r * H Polynomial.X ^ n) = J r * J p ^ n
        rw [← rel', mul_pow]
        ring
    obtain ⟨n, r, hr⟩ := allPoly (K b)
    exact ⟨n, r, by simpa only [HK] using hr⟩

  have unitFactors {S : Type} [CommMonoid S] {r s : S} (hu : IsUnit (r * s)) :
      IsUnit r ∧ IsUnit s := by
    obtain ⟨t, ht⟩ := (show r * s ∣ (1 : S) from hu.dvd)
    have hr : r * (s * t) = 1 := (mul_assoc r s t).symm.trans ht.symm
    have hs' : s * (r * t) = 1 := (mul_left_comm s r t).trans hr
    exact ⟨⟨⟨r, s * t, hr, (mul_comm _ _).trans hr⟩, rfl⟩,
      ⟨⟨s, r * t, hs', (mul_comm _ _).trans hs'⟩, rfl⟩⟩

  have factor : ∀ (n : ℕ) (r s : R), r * s = x ^ n →
      ∃ (k : ℕ) (v : R), IsUnit v ∧ r = x ^ k * v := by
    intro n
    induction n with
    | zero =>
      intro r s he
      have hu : IsUnit (r * s) := by rw [he, pow_zero]; exact isUnit_one
      exact ⟨0, r, (unitFactors hu).1, by simp⟩
    | succ n ih =>
      intro r s he
      have hd : x ∣ r * s := ⟨x ^ n, he.trans (pow_succ' _ _)⟩
      rcases hx.dvd_or_dvd hd with ⟨b, hb⟩ | ⟨b, hb⟩
      · subst r
        have h' : b * s = x ^ n := mul_left_cancel₀ hx.ne_zero (by
          rw [← mul_assoc, he, pow_succ'])
        obtain ⟨k, v, hv, hb⟩ := ih _ _ h'
        exact ⟨k + 1, v, hv, by rw [hb, pow_succ', mul_assoc]⟩
      · subst s
        have h' : r * b = x ^ n := mul_left_cancel₀ hx.ne_zero (by
          calc
            x * (r * b) = r * (x * b) := by ring
            _ = x * x ^ n := he.trans (pow_succ' _ _))
        exact ih _ _ h'

  have hirr : Irreducible (J x) := by
    refine ⟨hnu, ?_⟩
    intro b c hbc
    obtain ⟨n, r, hr⟩ := clearDen b
    obtain ⟨m, s, ht⟩ := clearDen c
    have hprod : r * s = x ^ (n + m + 1) := by
      apply hJ
      rw [map_mul, ← hr, ← ht, map_pow, pow_succ, pow_add]
      calc
        _ = ((J x) ^ n * (J x) ^ m) * (b * c) := by ring
        _ = _ := by rw [← hbc]
    obtain ⟨k', v, hv, hk⟩ := factor _ _ _ hprod
    rw [hk, map_mul, map_pow] at hr
    rcases le_total k' n with hkn | hnk
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hkn
      rw [hl, pow_add, mul_assoc] at hr
      have he := mul_left_cancel₀ (pow_ne_zero k' hJx) hr
      have hu : IsUnit ((J x) ^ l * b) := by rw [he]; exact hv.map J
      exact Or.inl (unitFactors hu).2
    · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hnk
      cases l with
      | zero =>
        have he : b = J v := mul_left_cancel₀ (pow_ne_zero n hJx) (by simpa [hl] using hr)
        exact Or.inl (by rw [he]; exact hv.map J)
      | succ l =>
        rw [hl, pow_add, mul_assoc] at hr
        have he := mul_left_cancel₀ (pow_ne_zero n hJx) hr
        have hh : J x * 1 = J x * ((J x) ^ l * J v * c) := by
          calc
            _ = b * c := by rw [mul_one, ← hbc]
            _ = _ := by rw [he, pow_succ']; ring
        have hu : IsUnit ((J x) ^ l * J v * c) := by
          rw [← mul_left_cancel₀ hJx hh]
          exact isUnit_one
        exact Or.inr (unitFactors hu).2

  have hC : Irreducible (Polynomial.C (J x)) := by
    let cc : Polynomial A →+* A := Polynomial.constantCoeff
    have cC (a : A) : cc (Polynomial.C a) = a := Polynomial.coeff_C_zero
    have cdeg (q : Polynomial A) (hq : q.natDegree = 0) : q = Polynomial.C (cc q) := by
      change q = Polynomial.C (q.coeff 0)
      first
      | exact Polynomial.eq_C_of_natDegree_eq_zero hq
      | ext i
        cases i with
        | zero => simp
        | succ i =>
          have ht : q.natDegree < i + 1 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt ht]
    refine ⟨?_, ?_⟩
    · intro hu
      have h : IsUnit (cc (Polynomial.C (J x))) := hu.map cc
      rw [cC] at h
      exact hnu h
    · intro u v huv
      have h0 : Polynomial.C (J x) ≠ (0 : Polynomial A) := by simpa using hJx
      have huv0 : u * v ≠ 0 := by rwa [← huv]
      have hu : u ≠ 0 := fun h => huv0 (by rw [h, zero_mul])
      have hv : v ≠ 0 := fun h => huv0 (by rw [h, mul_zero])
      have hd := congrArg Polynomial.natDegree huv
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hu hv] at hd
      have he : J x = cc u * cc v := calc
        J x = cc (Polynomial.C (J x)) := (cC _).symm
        _ = cc (u * v) := congrArg cc huv
        _ = _ := map_mul cc _ _
      have hor : IsUnit (cc u) ∨ IsUnit (cc v) := by
        apply hirr.isUnit_or_isUnit
        exact he
      rcases hor with h | h
      · left
        rw [cdeg u (by omega)]
        exact h.map (Polynomial.C : A →+* Polynomial A)
      · right
        rw [cdeg v (by omega)]
        exact h.map (Polynomial.C : A →+* Polynomial A)

  have hK : Irreducible (K (J x)) := by
    change Irreducible (e (Polynomial.C (J x)))
    refine ⟨?_, ?_⟩
    · intro h
      have h' : IsUnit (e.symm (e (Polynomial.C (J x)))) := h.map e.symm.toAlgHom
      rw [e.symm_apply_apply] at h'
      exact hC.not_isUnit h'
    · intro a b hab
      have hor : IsUnit (e.symm a) ∨ IsUnit (e.symm b) := by
        apply hC.isUnit_or_isUnit
        rw [← map_mul, ← hab, e.symm_apply_apply]
      rcases hor with ha | hb
      · left
        have h : IsUnit (e (e.symm a)) := ha.map e.toAlgHom
        rwa [e.apply_symm_apply] at h
      · right
        have h : IsUnit (e (e.symm b)) := hb.map e.toAlgHom
        rwa [e.apply_symm_apply] at h
  have hpK : Prime (K (J x)) := by
    first
    | exact hK.prime
    | letI : NormalizationMonoid R := Classical.choice inferInstance
      exact hK.prime
    | letI : NormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
      exact hK.prime
  have down {b : A} (h : K (J x) ∣ K b) : J x ∣ b := by
    obtain ⟨q, hq⟩ := h
    exact ⟨H q, by simpa only [map_mul, HK] using congrArg H hq⟩
  refine ⟨hproper, ?_⟩
  intro r s hrs
  obtain ⟨v, hv⟩ := memdiv hrs
  have hd : K (J x) ∣ K (J r) * K (J s) := by
    refine ⟨K v, ?_⟩
    calc
      _ = K (J (r * s)) := by rw [map_mul J, map_mul K]
      _ = _ := by rw [hv, map_mul]
  exact (hpK.dvd_or_dvd hd).imp (fun h => divmem (down h)) (fun h => divmem (down h))
```
