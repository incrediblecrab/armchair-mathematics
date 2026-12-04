```lean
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
      simpa using hh
    · omega
    · omega
  · rintro rfl
    exact ⟨fun _ => X (), fun _ _ => Or.inl ⟨(), rfl⟩, 0, by decide, by simp⟩

#check Nat.recOnMul
#check Nat.recOnPrime
#check Nat.exists_prime_and_dvd
#check Nat.div_lt_self
#check Ideal.Quotient.eq_zero_iff_mem
#check Ideal.Quotient.mk_surjective
#check isUnit_iff_exists_inv
#check Ideal.mem_iSup_of_mem
#check Ideal.span_singleton_le_iff_mem
```
