```lean
theorem patch_natCast_isUnit {S : Type*} [CommRing S] (n : ℕ) (hn : n ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → IsUnit (p : S)) : IsUnit (n : S) := by
  refine Nat.recOnMul (motive := fun m =>
    m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → IsUnit (p : S)) → IsUnit (m : S))
    ?_ ?_ ?_ ?_ n hn hp
  · intro h
    exact (h rfl).elim
  · intro _ _
    simp
  · intro p hpr _ h
    exact h p hpr dvd_rfl
  · intro a b ia ib hab h
    have ha : a ≠ 0 := fun e => hab (by simp [e])
    have hb : b ≠ 0 := fun e => hab (by simp [e])
    rw [Nat.cast_mul]
    exact (ia ha (fun p hpr hd => h p hpr (dvd_mul_of_dvd_left hd b))).mul
      (ib hb (fun p hpr hd => h p hpr (dvd_mul_of_dvd_right hd a)))

theorem patch_one_mem_of_denominator {R : Type*} [CommRing R] (J : Ideal R)
    {N : ℕ} (hN : N ≠ 0) (hz : (N : R) ∈ J)
    (hc : ∀ p : ℕ, p.Prime → p ∣ N → ∃ h : R, 1 - (p : R) * h ∈ J) :
    (1 : R) ∈ J := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ N → IsUnit (p : R ⧸ J) := by
    intro p hpr hd
    obtain ⟨h, hh⟩ := hc p hpr hd
    have heq : (1 : R ⧸ J) - (p : R ⧸ J) * Ideal.Quotient.mk J h = 0 := by
      simpa only [map_sub, map_one, map_mul, map_natCast] using
        (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hh
    exact isUnit_iff_exists_inv.mpr ⟨_, (sub_eq_zero.mp heq).symm⟩
  have hz' : (N : R ⧸ J) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hz
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (patch_natCast_isUnit N hN hp)
  rw [hz', zero_mul] at hv
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  simpa only [map_one] using hv.symm

theorem patch_joint_one_mem {R : Type*} [CommRing R] {N : ℕ} (hN : N ≠ 0)
    (I₀ : Ideal R) (I : {p : ℕ // p.Prime ∧ p ∣ N} → Ideal R)
    (hz : (N : R) ∈ I₀) (hc : ∀ p, ∃ h : R, 1 - (p.val : R) * h ∈ I p) :
    (1 : R) ∈ I₀ ⊔ ⨆ p, I p := by
  apply patch_one_mem_of_denominator _ hN
  · exact (show I₀ ≤ I₀ ⊔ ⨆ p, I p from le_sup_left) hz
  · intro p hpr hd
    let q : {p : ℕ // p.Prime ∧ p ∣ N} := ⟨p, hpr, hd⟩
    obtain ⟨h, hh⟩ := hc q
    exact ⟨h, (show (⨆ p, I p) ≤ I₀ ⊔ ⨆ p, I p from le_sup_right)
      (Ideal.mem_iSup_of_mem (S := I) q hh)⟩
```
