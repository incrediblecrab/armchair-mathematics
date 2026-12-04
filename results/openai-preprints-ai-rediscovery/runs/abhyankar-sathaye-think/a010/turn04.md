```lean
open MvPolynomial

private theorem chart_strip_prime_power {A : Type*} [CommRing A] [IsDomain A]
    {p v : A} (hp : Prime p) (hv : ¬ p ∣ v) (k : ℕ) :
    ∀ u : A, p ^ k ∣ u * v → p ^ k ∣ u := by
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    obtain ⟨w, hw⟩ := hu
    rw [pow_succ', mul_assoc] at hw
    obtain ⟨z, rfl⟩ :=
      (hp.dvd_or_dvd (show p ∣ u * v from ⟨_, hw⟩)).resolve_right hv
    have hz : z * v = p ^ k * w :=
      mul_left_cancel₀ hp.ne_zero ((mul_assoc p z v).symm.trans hw)
    obtain ⟨a, ha⟩ := ih z ⟨w, hz⟩
    exact ⟨a, by rw [ha, pow_succ', mul_assoc]⟩

private theorem chart_lift_rational_power
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] (f : A →+* R) (hf : Function.Injective f)
    (D : A) (N : ℕ) (hfree : ∀ p : A, Irreducible p → ¬ p ^ N ∣ D)
    (r : R) (w : A) (hw : f w = f D * r ^ N) :
    ∀ d : A, d ≠ 0 → ∀ s : A, f s = f d * r → ∃ z : A, f z = r := by
  intro d
  induction d using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun hn => (hn rfl).elim
  | unit d hu =>
    intro _ s hs
    obtain ⟨u, rfl⟩ := hu
    refine ⟨(↑(u⁻¹) : A) * s, ?_⟩
    rw [map_mul, hs, ← mul_assoc, ← map_mul]
    simp
  | mul d p _ hp ih =>
    intro hd s hs
    have he : D * s ^ N = (p * d) ^ N * w := by
      apply hf
      simp only [map_mul, map_pow, hs, hw, mul_pow] <;> ring
    have hdiv : p ^ N ∣ D * s ^ N :=
      ⟨d ^ N * w, he.trans (by rw [mul_pow, mul_assoc])⟩
    have hps : p ∣ s := by
      by_contra hn
      have hn' (j : ℕ) : ¬ p ∣ s ^ j := by
        induction j with
        | zero =>
          rw [pow_zero]
          intro h
          apply hp.not_isUnit
          first
          | exact isUnit_iff_dvd_one.mpr h
          | exact isUnit_of_dvd_one h
          | exact isUnit_of_dvd_unit h isUnit_one
        | succ j hj =>
          rw [pow_succ]
          exact fun h => (hp.prime.dvd_or_dvd h).elim hj hn
      exact hfree p hp (chart_strip_prime_power hp.prime (hn' N) N D hdiv)
    obtain ⟨z, hz⟩ := hps
    apply ih (fun h => hd (by rw [h, mul_zero])) z
    have hnp : f p ≠ 0 := fun h => hp.ne_zero (hf (h.trans (map_zero f).symm))
    apply mul_left_cancel₀ hnp
    calc
      f p * f z = f s := by rw [hz, map_mul]
      _ = f p * (f d * r) := by rw [hs, map_mul, mul_assoc]

/-- For a birational chart, a single power of each ambient generator detects
whether the chart is an automorphism: the exponent must exceed the degree
of the proposed common denominator for those powers. -/
set_option maxHeartbeats 800000 in
theorem chart_automorphism_of_power_test {n : ℕ}
    (θ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hθ : Function.Injective θ)
    (hbir : ∀ i : Fin n, ∃ d : MvPolynomial (Fin n) ℂ,
      d ≠ 0 ∧ θ d * X i ∈ θ.range)
    (D : MvPolynomial (Fin n) ℂ) (hD : D ≠ 0)
    (N : ℕ) (hN : D.totalDegree < N)
    (hpow : ∀ i : Fin n, θ D * X i ^ N ∈ θ.range) :
    ∃ φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ,
      φ.toAlgHom = θ := by
  classical
  have hfree (p : MvPolynomial (Fin n) ℂ) (hp : Irreducible p) :
      ¬ p ^ N ∣ D := by
    have hpos : 0 < p.totalDegree := by
      by_contra hn
      have hpc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hn)
      change p = C (p.coeff 0) at hpc
      have hc : p.coeff 0 ≠ 0 := by
        intro hz
        exact hp.ne_zero (hpc.trans (by rw [hz, map_zero]))
      apply hp.not_isUnit
      rw [hpc]
      exact (isUnit_iff_ne_zero.mpr hc).map (C (σ := Fin n))
    have lower (j : ℕ) : j ≤ (p ^ j).totalDegree := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero j hp.ne_zero) hp.ne_zero]
        omega
    rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := fun h => hD (by rw [hz, h, mul_zero])
    have he := congrArg MvPolynomial.totalDegree hz
    rw [totalDegree_mul_of_isDomain (pow_ne_zero N hp.ne_zero) hz0] at he
    have hle := lower N
    omega
  have pre (i : Fin n) : ∃ z, θ z = X i := by
    obtain ⟨d, hd, s, hs⟩ := hbir i
    obtain ⟨w, hw⟩ := hpow i
    exact chart_lift_rational_power θ.toRingHom hθ D N hfree (X i) w hw d hd s hs
  choose z hz using pre
  let b : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval z
  have hb : θ.comp b = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change θ (b (X i)) = X i
    exact (congrArg θ (show b (X i) = z i from aeval_X _ _)).trans (hz i)
  have hsurj : Function.Surjective θ := fun r => ⟨b r, DFunLike.congr_fun hb r⟩
  exact ⟨AlgEquiv.ofBijective θ ⟨hθ, hsurj⟩, rfl⟩
```
