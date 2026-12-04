```lean
namespace OrbitLine

open Polynomial

private theorem prime_in_kernel_below
    {R T : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing T] [IsDomain T] (v : R →+* T) (t : R) :
    t ≠ 0 → v t = 0 → ∃ f : R, Prime f ∧ v f = 0 ∧ f ∣ t := by
  let P (a : R) := a ≠ 0 → v a = 0 → ∃ f : R, Prime f ∧ v f = 0 ∧ f ∣ a
  have unitCase (u : R) (hu : IsUnit u) : P u := by
    intro _ h
    have hh := hu.map v
    rw [h] at hh
    exact (not_isUnit_zero hh).elim
  have step (p a : R) (hp : Prime p) (ih : P a) : P (p * a) := by
    intro hn hz
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact ⟨p, hp, h, ⟨a, rfl⟩⟩
    · have ha : a ≠ 0 := by rintro rfl; simp at hn
      obtain ⟨f, hf, hv, b, hb⟩ := ih ha h
      exact ⟨f, hf, hv, ⟨p * b, by rw [hb]; ring⟩⟩
  change P t
  induction t using UniqueFactorizationMonoid.induction_on_prime
  · intro hn
    exact (hn rfl).elim
  · apply unitCase
    assumption
  · apply step <;> assumption

private theorem horizontal_kernel
    {D T : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid (Polynomial D)]
    [CommRing T] [IsDomain T] (v : Polynomial D →+* T)
    (hC : ∀ d : D, v (Polynomial.C d) = 0 → d = 0)
    (hn : ∃ t : Polynomial D, t ≠ 0 ∧ v t = 0) :
    ∃ f : Polynomial D, Prime f ∧ v f = 0 ∧ 0 < f.natDegree ∧
      ∀ t, v t = 0 → f ∣ t := by
  classical
  let Q (n : ℕ) := ∃ t : Polynomial D, t ≠ 0 ∧ v t = 0 ∧ t.natDegree = n
  have ex : ∃ n, Q n := by
    obtain ⟨t, ht, hv⟩ := hn
    exact ⟨_, t, ht, hv, rfl⟩
  obtain ⟨m, hm, hvm, hmdeg⟩ := Nat.find_spec ex
  obtain ⟨f, hf, hvf, hfm⟩ := prime_in_kernel_below v m hm hvm
  have hmin (t : Polynomial D) (ht : t ≠ 0) (hv : v t = 0) :
      f.natDegree ≤ t.natDegree := calc
    _ ≤ m.natDegree := natDegree_le_of_dvd hfm hm
    _ = Nat.find ex := hmdeg
    _ ≤ _ := Nat.find_min' ex (show Q t.natDegree from ⟨t, ht, hv, rfl⟩)
  have hpos : 0 < f.natDegree := by
    by_contra! h
    have he := eq_C_of_natDegree_le_zero h
    have hc := hC (f.coeff 0) (he ▸ hvf)
    exact hf.ne_zero (he.trans (by simp [hc]))
  refine ⟨f, hf, hvf, hpos, ?_⟩
  intro t
  induction hd : t.natDegree using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    intro hv
    by_cases ht : t = 0
    · simp [ht]
    have le := hmin t ht hv
    have lf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
    have lt' : t.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ht
    let a := Polynomial.C f.leadingCoeff * t
    let b := Polynomial.monomial (t.natDegree - f.natDegree) t.leadingCoeff * f
    have hm' : Polynomial.monomial (t.natDegree - f.natDegree) t.leadingCoeff ≠ 0 := by
      simpa using lt'
    have da : a.natDegree = t.natDegree := by
      dsimp only [a]
      rw [natDegree_mul (Polynomial.C_ne_zero.mpr lf) ht, natDegree_C, zero_add]
    have db : b.natDegree = t.natDegree := by
      dsimp only [b]
      rw [natDegree_mul hm' hf.ne_zero, natDegree_monomial _ lt']
      omega
    have lc : a.leadingCoeff = b.leadingCoeff := by
      simp [a, b, leadingCoeff_mul, mul_comm]
    have hsub : f ∣ a - b := by
      by_cases hz : a - b = 0
      · simp [hz]
      have hle := (natDegree_sub_le a b).trans (max_le da.le db.le)
      have hne : (a - b).natDegree ≠ t.natDegree := by
        intro he
        have hac : a.coeff t.natDegree = a.leadingCoeff := by
          rw [← da, coeff_natDegree]
        have hbc : b.coeff t.natDegree = b.leadingCoeff := by
          rw [← db, coeff_natDegree]
        have hc : (a - b).coeff t.natDegree = 0 := by
          rw [coeff_sub, hac, hbc, lc, sub_self]
        rw [← he, coeff_natDegree] at hc
        exact (leadingCoeff_ne_zero.mpr hz) hc
      apply ih (a-b).natDegree (by omega) (a-b) rfl
      simp [a, b, hv, hvf]
    have hb : f ∣ b := dvd_mul_left _ _
    have ha : f ∣ Polynomial.C f.leadingCoeff * t := by
      simpa [a] using dvd_add hsub hb
    rcases hf.dvd_or_dvd ha with h | h
    · obtain ⟨k, hk⟩ := h
      exact (lf (hC _ (by rw [hk, map_mul, hvf, zero_mul]))).elim
    · exact h

private theorem pointed_aeval_injective
    {B A : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra B A]
    (ρ : A →ₐ[B] B) (s : A) (hs : s ≠ 0) (hρ : ρ s = 0) :
    Function.Injective (Polynomial.aeval s : Polynomial B →ₐ[B] A) := by
  have ker (p : Polynomial B) : Polynomial.aeval s p = 0 → p = 0 := by
    induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      intro hp
      by_contra hn
      have h := Polynomial.aeval_algHom_apply ρ s p
      rw [hp, map_zero, hρ] at h
      have hc : p.coeff 0 = 0 := by simpa [Polynomial.aeval_def] using h
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
      have hqn : q ≠ 0 := by rintro rfl; simp [hq] at hn
      have hd' := congrArg Polynomial.natDegree hq
      rw [natDegree_mul Polynomial.X_ne_zero hqn, natDegree_X] at hd'
      rw [hq, map_mul, Polynomial.aeval_X] at hp
      exact hqn (ih q.natDegree (by omega) q rfl ((mul_eq_zero.mp hp).resolve_left hs))
  intro p q h
  exact sub_eq_zero.mp (ker (p-q) (by rw [map_sub, h, sub_self]))

theorem cancellation_of_horizontal_section
    {B A D : Type} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A] [Algebra B A]
    [CommRing D] [IsDomain D] [Algebra B D] [UniqueFactorizationMonoid (Polynomial D)]
    (e : Polynomial A ≃ₐ[B] Polynomial D) (ρ : A →ₐ[B] B)
    (horiz : ∀ d : D, (e.symm (Polynomial.C d)).map ρ.toRingHom = 0 → d = 0)
    (hn : ∃ a : A, a ≠ algebraMap B A (ρ a)) :
    Nonempty (A ≃ₐ[B] Polynomial B) := by
  classical
  let v : Polynomial D →+* Polynomial B :=
    (Polynomial.mapRingHom ρ.toRingHom).comp e.symm.toRingEquiv.toRingHom
  let j : A →ₐ[B] Polynomial D := e.toAlgHom.comp Polynomial.CAlgHom
  have ji : Function.Injective j := e.injective.comp Polynomial.C_injective
  have jB (b : B) : j (algebraMap B A b) = Polynomial.C (algebraMap B D b) := j.commutes b
  have vj (a : A) : v (j a) = Polynomial.C (ρ a) := by
    change (e.symm (e (Polynomial.C a))).map ρ.toRingHom = _
    simp
  have center (a : A) : v (j (a - algebraMap B A (ρ a))) = 0 := by
    rw [vj, map_sub, ρ.commutes, Algebra.algebraMap_self_apply, sub_self, map_zero]
  have div_in (a : A) (ha : a ≠ 0) (k : Polynomial D) (hk : k ∣ j a) :
      ∃ b : A, j b = k := by
    change k ∣ e (Polynomial.C a) at hk
    have hdv : e.symm k ∣ Polynomial.C a := by simpa using map_dvd e.symm hk
    have hd := natDegree_le_of_dvd hdv (Polynomial.C_ne_zero.mpr ha)
    rw [natDegree_C] at hd
    refine ⟨(e.symm k).coeff 0, ?_⟩
    change e (Polynomial.C ((e.symm k).coeff 0)) = k
    rw [← eq_C_of_natDegree_le_zero hd, e.apply_symm_apply]
  obtain ⟨a₀, ha₀⟩ := hn
  let u := a₀ - algebraMap B A (ρ a₀)
  have hu : u ≠ 0 := sub_ne_zero.mpr ha₀
  have ju : j u ≠ 0 := fun h => hu (ji (h.trans (map_zero j).symm))
  obtain ⟨f, hf, hv, hd, hall⟩ :=
    horizontal_kernel v horiz ⟨j u, ju, center a₀⟩
  obtain ⟨s, hs⟩ := div_in u hu f (hall _ (center a₀))
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hf.ne_zero hs.symm
  have hρs : ρ s = 0 := by
    have h := vj s
    rw [hs, hv] at h
    exact Polynomial.C_injective (h.symm.trans (map_zero Polynomial.C).symm)
  refine ⟨(AlgEquiv.ofBijective (Polynomial.aeval s)
    ⟨pointed_aeval_injective ρ s hs0 hρs, ?_⟩).symm⟩
  intro a
  induction hdegree : (j a).natDegree using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    let t := a - algebraMap B A (ρ a)
    by_cases ht : t = 0
    · exact ⟨Polynomial.C (ρ a), (Polynomial.aeval_C s _).trans (sub_eq_zero.mp ht).symm⟩
    obtain ⟨q, hq⟩ := hall (j t) (center a)
    have hqt : q ∣ j t := ⟨f, hq.trans (mul_comm _ _)⟩
    obtain ⟨b, hb⟩ := div_in t ht q hqt
    have hq0 : q ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hq
      exact ht (ji (hq.trans (map_zero j).symm))
    have hle : (j t).natDegree ≤ (j a).natDegree := by
      dsimp only [t]
      rw [map_sub, jB]
      exact (natDegree_sub_le _ _).trans (by simp)
    rw [hq, natDegree_mul hf.ne_zero hq0] at hle
    obtain ⟨p, hp⟩ := ih (j b).natDegree (by rw [hb]; omega) b rfl
    have he : t = s * b := ji (by rw [hq, map_mul, hs, hb])
    refine ⟨Polynomial.X * p + Polynomial.C (ρ a), ?_⟩
    rw [map_add, map_mul, Polynomial.aeval_X, hp, Polynomial.aeval_C, ← he]
    exact sub_add_cancel _ _

end OrbitLine
```
