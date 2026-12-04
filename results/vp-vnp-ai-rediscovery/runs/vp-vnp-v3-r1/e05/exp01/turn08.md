REPORT:

Neither `answer_P` nor `answer_notP` was proved. The finite-obstruction reduction works for **every integer template**. Applying it to `P` still requires the missing proof that a particular template is complete, and the reduction does not produce certificates for all exponents.

**Two-index test.** Over a field, `X () + C c` has a one-gate circuit exactly when `c = 0`. Its only gate must be the variable or a constant. Equality with the variable forces `c = 0` by evaluation at zero; equality with a constant would give the same value at zero and one, forcing `1 = 0`. Conversely, when `c = 0` the variable gate suffices. Thus `x+2` works over `ZMod 2` and `x+3` over `ZMod 3`, but no field realizes both one-gate budgets. The joint certificate for the reduced scalar equations is `1 = 3 - 2`. The Lean proofs `two_index_one_gate_test` and `two_index_unit_certificate` produced no local errors.

**General result.** For `p : Family ℤ`, `templateImage p F` maps its coefficients into `F`. The strongest Lean theorem entered without local errors was:

```lean
theorem integer_template_hard_iff_finite_certificates (p : Family ℤ) :
    (∀ (F : Type) [Field F], templateImage p F ∉ VP F) ↔
      ∀ a, FullCertificate p a := by
  constructor
  · intro hh a
    apply (finite_unit_iff_no_common_field (budgetEq p a)).2
    rintro ⟨F, inst, φ, hφ⟩
    letI : Field F := inst
    exact hh F ⟨a, (solves_budgetEq_iff p F a).1 ⟨φ, hφ⟩⟩
  · intro h F inst hu
    obtain ⟨a, ha⟩ := hu
    obtain ⟨φ, hφ⟩ := (solves_budgetEq_iff p F a).2 ha
    exact (finite_unit_iff_no_common_field (budgetEq p a)).1 (h a) ⟨F, inst, φ, hφ⟩
```

Here `FullCertificate p a` means that the equations from finitely many indices generate an ideal containing `1`. The equivalence follows in three steps:

1. At index `n`, enumerate layouts with `n^a+a` gates and a designated output. Give each layout its own gate parameters and selector. The selectors are orthogonal idempotents summing to one, so exactly one is selected over a field. Multiply **every formal coefficient** of each layout’s output-minus-target polynomial by its selector and require the product to vanish. This enforces polynomial equality for the selected layout, including above the target degree. Conversely, an actual circuit supplies a layout, its constants, and a one-hot selector assignment.
2. Enforce the other VP bounds at the same exponent: include `1` among the equations if the variable count exceeds the budget, and require every target coefficient above the degree budget to vanish **after specialization**. A field-valued solution at all indices is therefore exactly a witness that this exponent works over that field.
3. If the joint ideal is proper, quotienting by a maximal ideal containing it gives **one field** solving all indices simultaneously. If it contains `1`, ideal membership uses only finitely many generators, hence finitely many indices. Such a certificate rules out every common field solution without requiring any single index to rule out every field.

**Build and remaining gap.** Replacing `coeff d p` by `p.coeff d` gave error-free replacement declarations for l09 and l11. The runner still compiled the faulty original prefix first, so the whole-file run exited `1`. The task directory contained no Lean source for `U_covers`, `collapse_of_covers`, `U_mem_VNP`, or `P_iff_U_hard`; I did not recover or audit that chain. Thus `certificate_transfer` is conditional on `P ↔ ∀ F, templateImage p F ∉ VP F`. The line gives an exact criterion for integer-template hardness, but neither an unconditional audited criterion for `P` nor a decision in either direction.
