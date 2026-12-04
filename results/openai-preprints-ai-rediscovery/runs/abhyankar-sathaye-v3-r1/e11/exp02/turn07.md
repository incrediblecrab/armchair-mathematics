```lean
open MvPolynomial
open scoped Polynomial

private theorem mix7_unit_of_dvd {R : Type*} [CommRing R] {p d : R}
    (h : p ∣ d) (hu : IsUnit d) : IsUnit p := by
  obtain ⟨w, hw⟩ := h
  rw [hw] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem mix7_extract {A R : Type*} [CommRing A] [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] (ρ : R →+* A) (d : R) :
    d ≠ 0 → ¬ IsUnit (ρ d) →
      ∃ p : R, Irreducible p ∧ p ∣ d ∧ ¬ IsUnit (ρ p) := by
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact (h rfl).elim
  | unit d h => intro _ hu; exact (hu (h.map ρ)).elim
  | mul d i _ hi ih =>
    intro hn hu
    by_cases h : IsUnit (ρ i)
    · have h' : ¬ IsUnit (ρ d) := fun e => hu (by rw [map_mul]; exact h.mul e)
      obtain ⟨p, hp, hd, he⟩ := ih (fun hz => hn (by rw [hz, mul_zero])) h'
      exact ⟨p, hp, hd.trans (dvd_mul_left d i), he⟩
    · exact ⟨i, hi, dvd_mul_right i d, h⟩

-- There is exactly one factor up to associates with nonunit residue.
-- Its multiplicity is one, regardless of the other multiplicities.
theorem mixed_unique_fiber_factor {A R : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hs : ∀ a, ρ (b a) = a)
    (a : A) (ha : Irreducible a) :
    ∃ p d : R, Irreducible p ∧ b a = p*d ∧ ¬ IsUnit (ρ p) ∧ IsUnit (ρ d) ∧
      ¬ p^2 ∣ b a ∧
      ∀ q : R, Irreducible q → q ∣ b a → (¬ IsUnit (ρ q) ↔ q ∣ p) := by
  have hn : b a ≠ 0 := fun e => ha.ne_zero (by rw [← hs a, e, map_zero])
  obtain ⟨p, hp, ⟨d, hd⟩, hnu⟩ := mix7_extract ρ (b a) hn (by
    rw [hs]; exact ha.not_isUnit)
  have he : a = ρ p * ρ d := by simpa only [hs, map_mul] using congrArg ρ hd
  have hu := (ha.isUnit_or_isUnit he).resolve_left hnu
  refine ⟨p, d, hp, hd, hnu, hu, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    have e : d = p*w := mul_left_cancel₀ hp.ne_zero (calc
      p*d = b a := hd.symm
      _ = p^2*w := hw
      _ = p*(p*w) := by ring)
    exact hnu (mix7_unit_of_dvd (map_dvd ρ (show p ∣ d from ⟨w, e⟩)) hu)
  · intro q hq hqd
    constructor
    · intro h
      rw [hd] at hqd
      exact (hq.prime.dvd_or_dvd hqd).resolve_right
        (fun e => h (mix7_unit_of_dvd (map_dvd ρ e) hu))
    · rintro ⟨w, hw⟩ h
      have hw' := (hp.isUnit_or_isUnit hw).resolve_left hq.not_isUnit
      exact hnu (by rw [hw, map_mul]; exact h.mul (hw'.map ρ))

-- An exact reducibility test over a single irreducible base divisor.
-- No UFD hypothesis and no assumption on the unit group are needed here.
theorem mixed_split_iff_based_divisor {A R : Type*} [CommRing A] [CommRing R]
    (b : A →+* R) (ρ : R →+* A) (hs : ∀ a, ρ (b a) = a)
    (a : A) (ha : Irreducible a) :
    ¬ Irreducible (b a) ↔ ∃ D : R, ¬ IsUnit D ∧ ρ D = 1 ∧ D ∣ b a := by
  have normalize (u : R) (hn : ¬ IsUnit u) (hr : IsUnit (ρ u)) (hd : u ∣ b a) :
      ∃ D : R, ¬ IsUnit D ∧ ρ D = 1 ∧ D ∣ b a := by
    obtain ⟨ε, hε⟩ := hr
    let D := b (↑ε⁻¹ : A) * u
    have hD : b (↑ε : A)*D = u := by
      dsimp only [D]
      rw [← mul_assoc, ← map_mul]
      simp
    refine ⟨D, ?_, ?_, (show D ∣ u from ⟨_, hD.symm.trans (mul_comm _ _)⟩).trans hd⟩
    · intro hu
      exact hn (by rw [← hD]; exact (ε.isUnit.map b).mul hu)
    · dsimp only [D]
      rw [map_mul, hs, ← hε]
      simp
  constructor
  · intro h
    by_contra hn
    apply h
    refine irreducible_iff.mpr ⟨fun hu => ha.not_isUnit (by
      simpa only [hs] using hu.map ρ), ?_⟩
    intro u v he
    have er : a = ρ u * ρ v := by simpa only [hs, map_mul] using congrArg ρ he
    rcases ha.isUnit_or_isUnit er with hu | hv
    · left
      by_contra hnu
      exact hn (normalize u hnu hu ⟨v, he⟩)
    · right
      by_contra hnv
      exact hn (normalize v hnv hv ⟨u, he.trans (mul_comm _ _)⟩)
  · rintro ⟨D, hn, hD, v, hv⟩ hi
    have hu := (hi.isUnit_or_isUnit hv).resolve_left hn
    have eq := congrArg ρ hv
    rw [hs, map_mul, hD, one_mul] at eq
    exact ha.not_isUnit (by rw [eq]; exact hu.map ρ)

theorem mixed_no_based_factor_iff {A R : Type*}
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hs : ∀ a, ρ (b a) = a) :
    (∀ a : A, Irreducible a → Irreducible (b a)) ↔
    ∀ (D : R) (s : A), s ≠ 0 → D ∣ b s → ρ D = 1 → IsUnit D := by
  constructor
  · intro hall D s hn hd hr
    by_contra hu
    have hD : D ≠ 0 := fun e => zero_ne_one (α := A) (by simpa [e] using hr)
    obtain ⟨p, hp, hpD, _⟩ := mix7_extract (RingHom.id R) D hD hu
    have hpr : IsUnit (ρ p) := mix7_unit_of_dvd (map_dvd ρ hpD) (by rw [hr]; exact isUnit_one)
    have aux (w : A) : w ≠ 0 → p ∣ b w → False := by
      induction w using WfDvdMonoid.induction_on_irreducible with
      | zero => intro e; exact (e rfl).elim
      | unit w hw => intro _ e; exact hp.not_isUnit (mix7_unit_of_dvd e (hw.map b))
      | mul w i _ hi ih =>
        intro hwi e
        rw [map_mul] at e
        rcases hp.prime.dvd_or_dvd e with h | h
        · obtain ⟨c, hc⟩ := h
          have hcu := ((hall i hi).isUnit_or_isUnit hc).resolve_left hp.not_isUnit
          have he : i = ρ p * ρ c := by simpa only [hs, map_mul] using congrArg ρ hc
          exact hi.not_isUnit (by rw [he]; exact hpr.mul (hcu.map ρ))
        · exact ih (fun hw => hwi (by rw [hw, mul_zero])) h
    exact aux s hn (hpD.trans hd)
  · intro hall a ha
    by_contra hn
    obtain ⟨D, hd, hr, hdiv⟩ := (mixed_split_iff_based_divisor b ρ hs a ha).mp hn
    exact hd (hall D a ha.ne_zero hdiv hr)

theorem mixed_power_repair_iff {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {m : ℕ} (b : MvPolynomial (Fin m) k →ₐ[k] R)
    (ρ : R →ₐ[k] MvPolynomial (Fin m) k) (hs : ∀ a, ρ (b a) = a)
    (σ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k)
    (i : Fin m) (D : R) (hD : ρ D = 1) (e : ℕ) :
    D^e ∣ b (σ (X i)) ↔
      ∃ b' : MvPolynomial (Fin m) k →ₐ[k] R,
        (∀ a, ρ (b' a) = a) ∧
        (∀ j, j ≠ i → b' (σ (X j)) = b (σ (X j))) ∧
        b (σ (X i)) = D^e * b' (σ (X i)) := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    have hr : σ (X i) = ρ v := by
      simpa only [hs, map_mul, map_pow, hD, one_pow, one_mul] using congrArg ρ hv
    let vals (j : Fin m) := if j = i then v else b (σ (X j))
    let t : MvPolynomial (Fin m) k →ₐ[k] R := aeval vals
    have tx (j : Fin m) : t (X j) = vals j := aeval_X _ _
    have ht : ρ.comp t = σ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      change ρ (t (X j)) = σ (X j)
      by_cases hj : j = i
      · subst j
        simpa [tx, vals] using hr.symm
      · simp [tx, vals, hj, hs]
    let b' := t.comp σ.symm.toAlgHom
    have hb' (j : Fin m) : b' (σ (X j)) = vals j := by
      change t (σ.symm (σ (X j))) = vals j
      rw [AlgEquiv.symm_apply_apply, tx]
    refine ⟨b', fun a => ?_, fun j hj => ?_, ?_⟩
    · exact (DFunLike.congr_fun ht (σ.symm a)).trans (σ.apply_symm_apply a)
    · simp [hb', vals, hj]
    · simpa only [hb', vals, if_pos rfl] using hv
  · rintro ⟨b', _, _, hv⟩
    exact ⟨_, hv⟩

theorem mixed_old_chart_not_birational {K : Type*} [Field K]
    (h : K) (hh : h ≠ 0) (p q : K[X]) (hp : p ≠ 0) :
    let Z : K[X] := (Polynomial.X - Polynomial.C 1) * Polynomial.X^4 *
      Polynomial.C (h⁻¹ ^ 2)
    Polynomial.X * p.comp Z ≠ q.comp Z := by
  let Z : K[X] := (Polynomial.X - Polynomial.C 1) * Polynomial.X^4 *
    Polynomial.C (h⁻¹ ^ 2)
  change Polynomial.X * p.comp Z ≠ q.comp Z
  have ha := Polynomial.X_sub_C_ne_zero (1 : K)
  have hb : (Polynomial.X : K[X])^4 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hc : (Polynomial.C (h⁻¹ ^ 2) : K[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hh))
  have hz : Z.natDegree = 5 := by
    dsimp only [Z]
    rw [Polynomial.natDegree_mul (mul_ne_zero ha hb) hc,
      Polynomial.natDegree_mul ha hb, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_pow, Polynomial.natDegree_X, Polynomial.natDegree_C]
  have hn : p.comp Z ≠ 0 := by
    intro he
    by_cases h0 : p.natDegree = 0
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hC, Polynomial.C_comp] at he
      exact hp (hC.trans he)
    · have hd := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_comp, hz, Polynomial.natDegree_zero] at hd
      omega
  intro he
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hn, Polynomial.natDegree_X,
    Polynomial.natDegree_comp, Polynomial.natDegree_comp, hz] at hd
  omega
```
