REPORT:

Neither `answer_P` nor `answer_notP` is proved. The profile characterization was established: `¬ P` holds exactly when **one field has one exponent bounding its entire worst-case profile**. The Turn 4 proof is:

```lean
theorem wf_notP_iff_profile :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (a : ℕ), ∀ m, W F m ≤ m ^ a + a := by
  constructor
  · intro hn
    obtain ⟨F, inst, he⟩ := notP_iff_field_eq.mp hn
    letI : Field F := inst
    exact ⟨F, inst, wf_profile_of_collapse F he.ge⟩
  · rintro ⟨F, inst, a, ha⟩
    letI : Field F := inst
    exact notP_iff_field_eq.mpr ⟨F, inst,
      Set.Subset.antisymm (vp_subset_vnp F) (wf_collapse_of_profile F a ha)⟩
```

**Why the maximum exists.** Specializing each witness variable to a bit preserves the verifier’s \(m\)-gate budget. Concatenating the \(2^r\) specialized circuits and adding their outputs costs at most \(2^r(m+1)\) gates. Since \(r\le m\), there is a least common output budget \(W_F(m)\), even over an infinite field. For an empty verifier class this is zero. For a nonempty class it is positive, since a zero-gate circuit has no output. Some verifier must fail at budget \(W_F(m)-1\); by circuit padding it fails at every smaller budget as well. Its minimum output size is therefore exactly \(W_F(m)\).

**Collapse implies a polynomial profile.** At index \(n\), choose a maximizing verifier for budget \(n+1\), which is nonempty because a one-gate constant verifier fits. The selected verifiers form a VP family with exponent \(1\), so their Boolean sums form one VNP family. Under collapse, that single family has a VP exponent \(a\). Hence \(W_F(n+1)\le n^a+a\le(n+1)^a+a\). This includes budget \(1\) at index \(0\); budget \(0\) has no verifier and \(W_F(0)=0\).

**A polynomial profile implies collapse.** For a VNP verifier family with exponent \(b\), rename the ordinary variables at index \(n\) to `Fin` of their cardinality. The resulting verifier fits budget \(m=n^b+b\). A profile bound with exponent \(k\) gives its output a circuit of size at most \(m^k+k\); renaming back costs no gates. Specialization does not increase total degree because each variable maps to a polynomial of degree at most one, and summation does not increase the maximum degree. Thus the variable count and degree remain at most \(m\). For \(n\ge2\), \(n^b+b\le n^{b+1}\); for \(n\le1\), \(n^b+b\le b+1\). These inequalities give one exponent dominating both \(m\) and \(m^k+k\) at every index.

Lean reported the displayed theorem’s type and no errors in the Turn 4 additions. The whole submission still exited with status 1: the supplied prefix uses `coeff d p` instead of `p.coeff d` in `l09`, and `l11` then fails downstream. Neither lemma is used by the profile proof; no clean whole-file build or axiom audit is claimed.

The line succeeds as a reduction, not as a decision: the unconditional bound obtained is exponential. It neither supplies a polynomial bound over any field nor rules one out over every field.
