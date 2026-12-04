```lean
section

local notation "Cp" => Polynomial.C
local notation "Yp" => Polynomial.X

private theorem orbit_eval_ext {R : Type} [CommRing R] [IsDomain R]
    {y : ℕ → R} (hy : Set.Infinite (Set.range y)) {p q : Polynomial R}
    (h : ∀ n, p.eval (y n) = q.eval (y n)) : p = q := by
  classical
  by_contra hn
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hn
  apply hy
  apply (p - q).roots.toFinset.finite_toSet.subset
  rintro x ⟨n, rfl⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hd).mpr
  change (p - q).eval (y n) = 0
  rw [Polynomial.eval_sub, h, sub_self]

private theorem orbit_subst {B R : Type} [CommRing B] [CommRing R]
    (i : B →+* R) (J : Polynomial B →+* R) (h : ∀ b, J (Cp b) = i b)
    (p : Polynomial B) : (p.map i).eval (J Yp) = J p := by
  have he : (Polynomial.evalRingHom (J Yp)).comp (Polynomial.mapRingHom i) = J := by
    apply Polynomial.ringHom_ext
    · intro b
      change ((Cp b).map i).eval (J Yp) = J (Cp b)
      rw [Polynomial.map_C, Polynomial.eval_C, h]
    · change (Polynomial.map i (Polynomial.X : Polynomial B)).eval (J Yp) = J Yp
      rw [Polynomial.map_X, Polynomial.eval_X]
  exact DFunLike.congr_fun he p

private theorem orbit_displacement_dvd {B : Type} [CommRing B]
    (F : Polynomial B →ₐ[B] Polynomial B) (p : Polynomial B) :
    F Yp - Yp ∣ F p - p := by
  have step (q : Polynomial B) (hq : F Yp - Yp ∣ F q - q) :
      F Yp - Yp ∣ F (q * Yp) - q * Yp := by
    obtain ⟨t, ht⟩ := hq
    refine ⟨F q + t * Yp, ?_⟩
    rw [map_mul]
    linear_combination Yp * ht
  induction p using Polynomial.induction_on with
  | C b =>
    rw [show F (Cp b) = Cp b from F.commutes b, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | monomial n b ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

theorem hyperplane_projection_of_quadratic_endomorphism
    {A B : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (F : Polynomial B →ₐ[B] Polynomial B) (b : B)
    (hF : F Yp = Yp ^ 2 + Cp b)
    (hstable : ∀ a : A, ∃ c : A, e (Cp c) = F (e (Cp a))) :
    ∀ a : A, ∃ c : A, e (Cp c) = Cp ((e (Cp a)).coeff 0) := by
  classical
  let I : A →ₐ[ℂ] Polynomial B := e.toAlgHom.comp Polynomial.CAlgHom
  let S : Subalgebra ℂ (Polynomial B) := I.range
  have hc (J : Polynomial B →ₐ[B] Polynomial B) (v : B) : J (Cp v) = Cp v :=
    J.commutes v
  have stable {r : Polynomial B} (hr : r ∈ S) : F r ∈ S := by
    obtain ⟨a, ha⟩ := hr
    change e (Cp a) = r at ha
    rw [← ha]
    exact hstable a
  have iterS (n : ℕ) {r : Polynomial B} (hr : r ∈ S) : (F ^ n) r ∈ S := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [pow_succ']
      exact stable ih
  have factorS {p r : Polynomial B} (hr : r ∈ S) (hn : r ≠ 0) (hd : p ∣ r) :
      p ∈ S := by
    obtain ⟨a, ha⟩ := hr
    change e (Cp a) = r at ha
    obtain ⟨q, hq⟩ := hd
    have hm : Cp a = e.symm p * e.symm q := by
      apply e.injective
      rw [ha, hq, map_mul, e.apply_symm_apply, e.apply_symm_apply]
    have hn' : e.symm p * e.symm q ≠ 0 := by
      intro hz
      apply hn
      rw [← ha, hm, hz, map_zero]
    have hp : e.symm p ≠ 0 := by rintro hz; simp [hz] at hn'
    have hq' : e.symm q ≠ 0 := by rintro hz; simp [hz] at hn'
    have hh := congrArg Polynomial.natDegree hm
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hp hq'] at hh
    have he := Polynomial.eq_C_of_natDegree_eq_zero
      (show (e.symm p).natDegree = 0 by omega)
    exact ⟨(e.symm p).coeff 0, show e (Cp _) = p by rw [← he, e.apply_symm_apply]⟩
  let y (n : ℕ) : Polynomial B := (F ^ n) Yp
  have hy (n : ℕ) : y (n + 1) = y n ^ 2 + Cp b := by
    change (F ^ (n + 1)) Yp = (F ^ n) Yp ^ 2 + Cp b
    rw [pow_succ]
    change (F ^ n) (F Yp) = _
    rw [hF, map_add, map_pow, hc]
  have deg_step (p : Polynomial B) (hp : 0 < p.natDegree) :
      (p ^ 2 + Cp b).natDegree = p.natDegree + p.natDegree := by
    have hlt : (Cp b).natDegree < (p ^ 2).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow]
    omega
  have pos (n : ℕ) : 0 < (y n).natDegree := by
    induction n with
    | zero => change 0 < (Polynomial.X : Polynomial B).natDegree; simp
    | succ n ih => rw [hy, deg_step _ ih]; omega
  have mono : StrictMono (fun n => (y n).natDegree) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (y n).natDegree < (y (n + 1)).natDegree
    rw [hy, deg_step _ (pos n)]
    have := pos n
    omega
  have hinf : Set.Infinite (Set.range y) :=
    Set.infinite_range_of_injective (fun m n h => mono.injective (congrArg Polynomial.natDegree h))
  have ev (n : ℕ) (p : Polynomial B) : (p.map Cp).eval (y n) = (F ^ n) p :=
    orbit_subst Cp (F ^ n).toRingHom (hc _) p
  let ρ : Polynomial B →+* Polynomial B :=
    (I.comp ((qc_cc A).comp e.symm.toAlgHom)).toRingHom
  have fixS {r : Polynomial B} (hr : r ∈ S) : ρ r = r := by
    obtain ⟨v, hv⟩ := hr
    change e (Cp v) = r at hv
    rw [← hv]
    change e (Cp ((e.symm (e (Cp v))).coeff 0)) = e (Cp v)
    rw [e.symm_apply_apply, Polynomial.coeff_C_zero]
  intro a
  let p := e (Cp a)
  have hp : p ∈ S := ⟨a, rfl⟩
  change Cp (p.coeff 0) ∈ S
  by_cases h : F p = p
  · have hf (n : ℕ) : (F ^ n) p = p := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        change F ((F ^ n) p) = p
        rw [ih, h]
    have he : p.map Cp = Cp p := by
      apply orbit_eval_ext hinf
      intro n
      rw [ev, hf, Polynomial.eval_C]
    have hh : Cp (p.coeff 0) = p := by
      simpa only [Polynomial.coeff_map, Polynomial.coeff_C_zero] using
        congrArg (fun z : Polynomial (Polynomial B) => z.coeff 0) he
    simpa only [hh] using hp
  · let d := F Yp - Yp
    have hd : d ∈ S :=
      factorS (S.sub_mem (stable hp) hp) (sub_ne_zero.mpr h) (orbit_displacement_dvd F p)
    have hd0 : d ≠ 0 := by
      intro hz
      obtain ⟨t, ht⟩ := orbit_displacement_dvd F p
      change F p - p = d * t at ht
      rw [hz, zero_mul] at ht
      exact h (sub_eq_zero.mp ht)
    have hid : F d - d = d * (2 * Yp + d - 1) := by
      simp only [d, map_sub, map_add, map_pow, hF, hc]
      ring
    have hl : 2 * Yp + d - 1 ∈ S := by
      by_cases hz : 2 * Yp + d - 1 = 0
      · simpa only [hz] using S.zero_mem
      apply factorS (S.sub_mem (stable hd) hd)
      · rw [hid]
        exact mul_ne_zero hd0 hz
      · exact ⟨d, hid.trans (mul_comm _ _)⟩
    have htwo : 2 * Yp ∈ S := by
      simpa only [sub_add_cancel, add_sub_cancel_right] using
        S.sub_mem (S.add_mem hl S.one_mem) hd
    have h2 : (2 : Polynomial B) ≠ 0 := by
      have hh := (algebraMap ℂ (Polynomial B)).injective.ne (show (2 : ℂ) ≠ 0 by norm_num)
      simpa using hh
    have hY : (Polynomial.X : Polynomial B) ∈ S :=
      factorS htwo (mul_ne_zero h2 Polynomial.X_ne_zero) ⟨2, mul_comm _ _⟩
    have he : p.map (ρ.comp Cp) = p.map Cp := by
      apply orbit_eval_ext hinf
      intro n
      have hh := orbit_subst (ρ.comp Cp) (ρ.comp (F ^ n).toRingHom)
        (fun v => congrArg ρ (hc (F ^ n) v)) p
      change (p.map (ρ.comp Cp)).eval (ρ (y n)) = ρ ((F ^ n) p) at hh
      rw [show ρ (y n) = y n from fixS (iterS n hY), fixS (iterS n hp)] at hh
      exact hh.trans (ev n p).symm
    have hh : ρ (Cp (p.coeff 0)) = Cp (p.coeff 0) := by
      simpa only [Polynomial.coeff_map, RingHom.comp_apply] using
        congrArg (fun z : Polynomial (Polynomial B) => z.coeff 0) he
    rw [← hh]
    exact ⟨(e.symm (Cp (p.coeff 0))).coeff 0, rfl⟩

end
```
