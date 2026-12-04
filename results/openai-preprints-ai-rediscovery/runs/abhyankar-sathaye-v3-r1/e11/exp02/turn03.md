```lean
def MixedVertical {A R : Type*} [CommRing A] [CommRing R] (b : A →+* R) (r : R) : Prop :=
  ∃ s : A, s ≠ 0 ∧ r ∣ b s

def MixedBased {A R : Type*} [CommRing A] [CommRing R]
    (b : A →+* R) (ρ : R →+* A) (r : R) : Prop :=
  MixedVertical b r ∧ ρ r = 1

private theorem mixV_dvd {A R : Type*} [CommRing A] [CommRing R]
    {b : A →+* R} {x y : R} (h : x ∣ y) (hy : MixedVertical b y) : MixedVertical b x := by
  obtain ⟨s, hs, hd⟩ := hy
  exact ⟨s, hs, h.trans hd⟩

private theorem mixB_mul {A R : Type*} [CommRing A] [IsDomain A] [CommRing R]
    {b : A →+* R} {ρ : R →+* A} {x y : R} (hx : MixedBased b ρ x)
    (hy : MixedBased b ρ y) : MixedBased b ρ (x*y) := by
  obtain ⟨⟨s, hs, h₁⟩, ex⟩ := hx
  obtain ⟨⟨t, ht, h₂⟩, ey⟩ := hy
  exact ⟨⟨s*t, mul_ne_zero hs ht, by rw [map_mul]; exact mul_dvd_mul h₁ h₂⟩,
    by rw [map_mul, ex, ey, one_mul]⟩

private theorem mixV_over_prime {A R : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [CommRing R] (b : A →+* R) {p : R} (hp : Prime p)
    (hv : MixedVertical b p) : ∃ a : A, Irreducible a ∧ p ∣ b a := by
  obtain ⟨s, hs, hd⟩ := hv
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs rfl).elim
  | unit s hu =>
    obtain ⟨v, e⟩ := hd
    have H := hu.map b
    rw [e] at H
    exact (hp.not_isUnit (isUnit_of_mul_isUnit_left H)).elim
  | mul s i _ hi ih =>
    rw [map_mul] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨i, hi, h⟩
    · exact ih (fun hz => hs (by rw [hz, mul_zero])) h

private theorem mixV_normalize {A R : Type*} [CommRing A] [CommRing R]
    (b : A →+* R) (ρ : R →+* A) (hsec : ∀ a, ρ (b a) = a) {r : R}
    (hv : MixedVertical b r) (hu : IsUnit (ρ r)) :
    ∃ w : R, MixedBased b ρ w ∧ b (ρ r) * w = r := by
  obtain ⟨e, he⟩ := hu
  let w := b (↑e⁻¹ : A) * r
  have hw : b (ρ r) * w = r := by
    change b (ρ r) * (b (↑e⁻¹ : A) * r) = r
    rw [← he, ← mul_assoc, ← map_mul]
    simp
  refine ⟨w, ⟨mixV_dvd (show w ∣ r from ⟨_, hw.symm.trans (mul_comm _ _)⟩) hv, ?_⟩, hw⟩
  change ρ (b (↑e⁻¹ : A) * r) = 1
  rw [map_mul, hsec, ← he]
  simp

-- A generic-curve unit numerator r, divided by its section value, is a
-- quotient of integral vertical elements BOTH having residue exactly one.
theorem mixed_vertical_normal_form {A R : Type*}
    [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hsec : ∀ a, ρ (b a) = a) (r : R)
    (hr : MixedVertical b r) :
    ∃ u v : R, MixedBased b ρ u ∧ MixedBased b ρ v ∧ r*v = b (ρ r)*u := by
  have oneB : MixedBased b ρ 1 :=
    ⟨⟨1, one_ne_zero, one_dvd _⟩, map_one ρ⟩
  have atom (p : R) (hp : Irreducible p) (hv : MixedVertical b p) :
      ∃ u v : R, MixedBased b ρ u ∧ MixedBased b ρ v ∧ p*v = b (ρ p)*u := by
    by_cases h : IsUnit (ρ p)
    · obtain ⟨w, hw, he⟩ := mixV_normalize b ρ hsec hv h
      exact ⟨w, 1, hw, oneB, by rw [mul_one, he]⟩
    obtain ⟨a, ha, c, hc⟩ := mixV_over_prime b hp.prime hv
    have e : a = ρ p * ρ c := by
      simpa only [hsec, map_mul] using congrArg ρ hc
    have hcu := (ha.isUnit_or_isUnit e).resolve_left h
    have cv : MixedVertical b c := ⟨a, ha.ne_zero, p, hc.trans (mul_comm _ _)⟩
    obtain ⟨w, hw, he⟩ := mixV_normalize b ρ hsec cv hcu
    refine ⟨1, w, oneB, hw, ?_⟩
    rw [mul_one]
    apply mul_left_cancel₀ (hcu.map b).ne_zero
    calc
      b (ρ c) * (p*w) = p * (b (ρ c)*w) := by ring
      _ = b a := by rw [he, ← hc]
      _ = b (ρ c) * b (ρ p) := by rw [e, map_mul, mul_comm]
  induction r using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    obtain ⟨s, hs, hd⟩ := hr
    exact (hs (by simpa [hsec] using map_dvd ρ hd)).elim
  | unit r h =>
    obtain ⟨w, hw, he⟩ := mixV_normalize b ρ hsec hr (h.map ρ)
    exact ⟨w, 1, hw, oneB, by rw [mul_one, he]⟩
  | mul r i _ hi ih =>
    obtain ⟨u, v, hu, hv, e⟩ := ih (mixV_dvd (dvd_mul_left r i) hr)
    obtain ⟨w, z, hw, hz, f⟩ := atom i hi (mixV_dvd (dvd_mul_right i r) hr)
    refine ⟨w*u, z*v, mixB_mul hw hu, mixB_mul hz hv, ?_⟩
    calc
      i*r*(z*v) = (i*z)*(r*v) := by ring
      _ = b (ρ (i*r))*(w*u) := by rw [f, e, map_mul, map_mul]; ring
```
