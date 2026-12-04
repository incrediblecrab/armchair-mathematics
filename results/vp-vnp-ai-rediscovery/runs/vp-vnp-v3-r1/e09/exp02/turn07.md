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
      simp at hh
    · omega
    · omega
  · rintro rfl
    exact ⟨fun _ => X (), fun _ _ => Or.inl ⟨(), rfl⟩, 0, by decide, by simp⟩

def patchCofactor (t : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ t.erase p, q

theorem patch_cofactors_infeasible (t : Finset ℕ) (ht : t.Nonempty)
    (hprime : ∀ q ∈ t, Nat.Prime q) (F : Type) [Field F] :
    ¬ ∀ p ∈ t, Computes (X () + C (patchCofactor t p : F) : MvPolynomial Unit F) 1 := by
  intro hall
  have hc : ringChar F ≠ 1 := by
    intro he
    have hz := (CharP.cast_eq_zero_iff F (ringChar F) 1).mpr (by simp [he])
    exact one_ne_zero (α := F) (by simpa only [Nat.cast_one] using hz)
  have heq (q : ℕ) (hq : q ∈ t) (hz : (q : F) = 0) : q = ringChar F :=
    ((hprime q hq).dvd_iff_eq hc).mp ((CharP.cast_eq_zero_iff F (ringChar F) q).mp hz)
  obtain ⟨p, hp, hn⟩ : ∃ p ∈ t, ∀ q ∈ t.erase p, (q : F) ≠ 0 := by
    by_cases hz : ∃ q ∈ t, (q : F) = 0
    · obtain ⟨p, hp, hz⟩ := hz
      refine ⟨p, hp, ?_⟩
      intro q hq hzero
      obtain ⟨hne, hqt⟩ := Finset.mem_erase.mp hq
      exact hne ((heq q hqt hzero).trans (heq p hp hz).symm)
    · obtain ⟨p, hp⟩ := ht
      exact ⟨p, hp, fun q hq hzero => hz ⟨q, (Finset.mem_erase.mp hq).2, hzero⟩⟩
  have hz := (patch_one_gate_iff _).mp (hall p hp)
  have hnz : (∏ q ∈ t.erase p, (q : F)) ≠ 0 := by
    first | exact Finset.prod_ne_zero_iff.mpr hn | exact Finset.prod_ne_zero hn
  apply hnz
  simpa only [patchCofactor, Nat.cast_prod] using hz

theorem patch_cofactors_delete_feasible (t : Finset ℕ) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ t) :
    ∀ q ∈ t.erase p, Computes
      (X () + C (patchCofactor t q : ZMod p) : MvPolynomial Unit (ZMod p)) 1 := by
  intro q hq
  apply (patch_one_gate_iff _).mpr
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  have hmem : p ∈ t.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hp⟩
  exact Finset.dvd_prod_of_mem id hmem
```
