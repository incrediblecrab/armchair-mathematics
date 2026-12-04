```lean
private theorem mixed_unit_of_dvd {R : Type*} [CommRing R] {a b : R}
    (hd : a ∣ b) (hb : IsUnit b) : IsUnit a := by
  obtain ⟨c, hc⟩ := hd
  rw [hc] at hb
  exact isUnit_of_mul_isUnit_left hb

private theorem mixed_prime_over_factor
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] (f : A →+* R) {p : R} (hp : Prime p) (s : A) :
    s ≠ 0 → p ∣ f s → ∃ a : A, Irreducible a ∧ a ∣ s ∧ p ∣ f a := by
  induction s using WfDvdMonoid.induction_on_irreducible with
  | zero => intro hn; exact (hn rfl).elim
  | unit s hs =>
    intro _ hd
    exact (hp.not_unit (mixed_unit_of_dvd hd (hs.map f))).elim
  | mul s i _ hi ih =>
    intro hn hd
    rw [map_mul] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨i, hi, dvd_mul_right i s, h⟩
    · obtain ⟨a, ha, has, haf⟩ := ih (fun hz => hn (by rw [hz, mul_zero])) h
      exact ⟨a, ha, has.trans (dvd_mul_left s i), haf⟩

private theorem mixed_prime_over_residue
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hsec : ∀ s, ρ (b s) = s)
    {p : R} (hp : Irreducible p) {a s : A} (ha : Irreducible a)
    (hs : s ≠ 0) (hd : p ∣ b s) (hr : a ∣ ρ p) : p ∣ b a := by
  obtain ⟨j, hj, _, hpj⟩ := mixed_prime_over_factor b hp.prime s hs hd
  have hdj : ρ p ∣ j := by simpa only [hsec] using map_dvd ρ hpj
  obtain ⟨c, hc⟩ := hr.trans hdj
  have hu := (hj.isUnit_or_isUnit hc).resolve_left ha.not_isUnit
  rw [hc, map_mul] at hpj
  exact (hp.prime.dvd_or_dvd hpj).resolve_right
    (fun h => hp.not_isUnit (mixed_unit_of_dvd h (hu.map b)))

-- On elements inverted on the generic curve, taking the section residue
-- preserves the absence of a common irreducible factor.
theorem mixed_generic_coprime_residues
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hsec : ∀ s, ρ (b s) = s)
    {u v : R} {s t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : u ∣ b s) (hv : v ∣ b t)
    (hc : ∀ p : R, Irreducible p → p ∣ u → ¬ p ∣ v)
    {a : A} (ha : Irreducible a) (hau : a ∣ ρ u) : ¬ a ∣ ρ v := by
  have nz {w : R} {d : A} (hd : d ≠ 0) (hw : w ∣ b d) : w ≠ 0 := by
    intro hz
    have he := map_dvd ρ hw
    exact hd (by simpa [hz, hsec] using he)
  intro hav
  obtain ⟨p, hp, hpu, hap⟩ := mixed_prime_over_factor ρ ha.prime u (nz hs hu) hau
  obtain ⟨q, hq, hqv, haq⟩ := mixed_prime_over_factor ρ ha.prime v (nz ht hv) hav
  have hp' := mixed_prime_over_residue b ρ hsec hp ha hs (hpu.trans hu) hap
  have hq' := mixed_prime_over_residue b ρ hsec hq ha ht (hqv.trans hv) haq
  obtain ⟨c, he⟩ := hp'
  have har := congrArg ρ he
  rw [hsec, map_mul] at har
  have hcu := (ha.isUnit_or_isUnit har).resolve_left
    (fun h => ha.not_isUnit (mixed_unit_of_dvd hap h))
  rw [he] at hq'
  rcases hq.prime.dvd_or_dvd hq' with h | h
  · exact hc q hq (h.trans hpu) hqv
  · exact ha.not_isUnit (mixed_unit_of_dvd (haq.trans (map_dvd ρ h)) hcu)

theorem mixed_generic_reduced_unit_residue
    {A R : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (b : A →+* R) (ρ : R →+* A) (hsec : ∀ s, ρ (b s) = s)
    {u v : R} {s t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (hu : u ∣ b s) (hv : v ∣ b t)
    (hc : ∀ p : R, Irreducible p → p ∣ u → ¬ p ∣ v)
    (he : ρ u = ρ v) : IsUnit (ρ u) ∧ IsUnit (ρ v) := by
  have hd : ρ u ∣ s := by simpa only [hsec] using map_dvd ρ hu
  have hn : ρ u ≠ 0 := fun h => hs (by simpa [h] using hd)
  have nofactor (a : A) (ha : Irreducible a) (h : a ∣ ρ u) : False :=
    mixed_generic_coprime_residues b ρ hsec hs ht hu hv hc ha h (he ▸ h)
  have aux (r : A) : r ≠ 0 → (∀ a : A, Irreducible a → a ∣ r → False) → IsUnit r := by
    induction r using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact (h rfl).elim
    | unit r h => exact fun _ _ => h
    | mul r i _ hi _ => exact fun _ h => (h i hi (dvd_mul_right i r)).elim
  have H := aux _ hn nofactor
  exact ⟨H, he ▸ H⟩
```
