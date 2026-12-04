```lean
theorem patch_prime_fiber {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) :
    (1 : R) ∈ I ⊔ Ideal.span ({(p : R)} : Set R) ↔
      ∃ h : R, 1 - (p : R) * h ∈ I := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hy
    refine ⟨h, ?_⟩
    rwa [← hxy, add_sub_cancel_right]
  · rintro ⟨h, hh⟩
    exact ⟨_, hh, _, Ideal.mem_span_singleton.mpr ⟨h, rfl⟩, sub_add_cancel _ _⟩

theorem patch_one_gate_iff {F : Type} [Field F] (c : F) :
    Computes (X () + C c : MvPolynomial Unit F) 1 ↔ c = 0 := by
  constructor
  · rintro ⟨l, hl, k, hk, hout⟩
    have hk0 : k = 0 := by omega
    subst k
    rcases hl 0 (by decide) with ⟨v, hv⟩ | ⟨b, hb⟩ | ⟨i, hi, _⟩ | ⟨i, hi, _⟩
    · simpa using congrArg (MvPolynomial.eval fun _ : Unit => (0 : F)) (hout.symm.trans hv)
    · have hcb : c = b := by
        simpa using congrArg (MvPolynomial.eval fun _ : Unit => (0 : F)) (hout.symm.trans hb)
      subst b
      have hh := congrArg (MvPolynomial.eval fun _ : Unit => (1 : F)) (hout.symm.trans hb)
      simp at hh
    · omega
    · omega
  · rintro rfl
    exact ⟨fun _ => X (), fun _ _ => Or.inl ⟨(), rfl⟩, 0, by decide, by simp⟩

def patchGate (F : Type) [Field F] (n : ℕ) : Prop :=
  Computes (X () + C (n : F) : MvPolynomial Unit F) 1

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem patch_pairs_feasible :
    (patchGate (ZMod 2) 6 ∧ patchGate (ZMod 2) 10) ∧
    (patchGate (ZMod 3) 6 ∧ patchGate (ZMod 3) 15) ∧
    (patchGate (ZMod 5) 10 ∧ patchGate (ZMod 5) 15) := by
  simp only [patchGate, patch_one_gate_iff]
  decide

theorem patch_exceptional_certificates :
    (1 - 2 * (8 : ℤ)) ∈ Ideal.span ({(15 : ℤ)} : Set ℤ) ∧
    (1 - 3 * (-3 : ℤ)) ∈ Ideal.span ({(10 : ℤ)} : Set ℤ) := by
  constructor
  · exact Ideal.mem_span_singleton.mpr ⟨-1, by norm_num⟩
  · exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩

#check Ideal.Quotient.field
#check Ideal.Quotient.mk_ker
#check Ideal.eq_top_iff_one
#check IsFractionRing.injective
#check CharZero.of_injective_natCast
#check charZero_of_inj_zero
#check CharP.cast_eq_zero_iff
#check IsLocalization.eq_iff_exists
#check IsLocalization.map_eq_zero_iff
#check IsLocalization.mk'_eq_zero_iff
#check Ideal.Quotient.algebraMap_eq
```
