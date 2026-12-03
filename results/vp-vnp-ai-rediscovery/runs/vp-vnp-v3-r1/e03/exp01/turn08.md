REPORT:

Neither `answer_P` nor `answer_notP` was proved. The uniform-budget characterization was obtained: **over each field, `VP F = VNP F` if and only if one exponent bounds the Boolean sums of all budgeted verifiers.** Turn 7 contains its proof and all new dependencies, from `boolSum` through `notP_iff_uniform_budget`. Lean reported no errors in that portion. The whole file did not compile cleanly, and there was no axiom audit.

The resulting reduction is:

```lean
theorem notP_iff_uniform_budget :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (a : ℕ), ∀ m : ℕ, B F m (m^a+a) := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨F, inst, h⟩
    letI : Field F := inst
    exact ⟨F, inst, (vp_eq_vnp_iff_uniform_budget F).mp h⟩
  · rintro ⟨F, inst, a, h⟩
    letI : Field F := inst
    exact ⟨F, inst, (vp_eq_vnp_iff_uniform_budget F).mpr ⟨a,h⟩⟩
```

Here `B F m s` says that every verifier with at most `m` variables including witnesses, total degree at most `m`, and an `m`-gate circuit has a Boolean sum with an `s`-gate circuit.

**Why one exponent suffices.** The proof avoids choosing successively larger counterexample indices. Substituting a Boolean assignment preserves the verifier's gate budget: a witness gate becomes a constant gate. Starting with a zero gate and appending one specialized circuit and one addition per assignment gives `B F m (1 + 2^m * (m+1))`. Thus, for each positive budget `n+1`, there is a least output budget `k` that works for every verifier. If `k > 0`, choose a verifier that fails at `k-1`. Any circuit for its sum must use at least `k` gates, since a smaller circuit could be padded to `k-1`. If `k = 0`, every budget works by padding, so the zero verifier suffices.

Choose one such worst verifier for each `n+1`. Their Boolean sums form a single VNP family: the verifiers themselves meet the VP bound `n^1+1`. Under collapse, the sum family has one VP exponent `a`. At index `m`, its `m^a+a` gate bound therefore works for every verifier of budget `m+1`, hence also for every verifier of budget `m` by padding. In the converse direction, apply the uniform bound to each VNP verifier at `m = n^b+b`, where `b` is its VP exponent. Substituting bits and summing cannot increase total degree. The free-variable count and degree are therefore at most `m`, and the circuit size is at most `m^a+a`. `budget_comp` bounds both by `n^c+c` for one `c`, including at `n=0,1`.

**Fixed-budget first-order encoding.** Turn 7 also reached `finiteBudget_iff_layoutBudget` without errors in those declarations. For fixed `m,s`, enumerate the finitely many variable counts and circuit layouts. For an input layout `D`, replace its scalar gates by parameters `A`, obtaining a polynomial `Q_D` over `ℕ[A]`. Universally quantify `A`. The degree guard requires each coefficient of `Q_D` above degree `m` to vanish **after specialization**; imposing a degree bound before specialization would incorrectly exclude circuits with cancellations. The consequent is a finite disjunction over output layouts `E`, existentially quantifying their scalars. Compare the coefficients of their output with those of the Boolean sum of `Q_D` on the union of the two symbolic supports. Outside that union both coefficients are zero. This encodes formal polynomial equality even over finite fields.

The Lean sentence proof is **incomplete**: `nat_ringTerm` failed at the zero cast, and `exists_paramTerm` left `v (h i) = (v ∘ h) i` under multiplication. The printed types of `realize_fixedBudgetSentence` and `collapse_transfer` do not certify them. Separately, the supplied prefix failed at `coeff d p` in l09 and downstream in l11; the pinned `MvPolynomial.as_sum` uses `p.coeff d`. The uniform-budget proof does not use l09 or l11.

The encoding gives a conditional transfer target: fix **one** `a`. If for every `m` the sentence for `B F m (m^a+a)` holds over algebraic closures in infinitely many prime characteristics, it holds in characteristic zero for that `m`. Otherwise completeness of algebraically closed fields of characteristic zero gives its negation there, and compactness makes that negation hold outside finitely many prime characteristics. The infinite prime sets may thus depend on `m`; the exponent may not. No such exponent was found, nor was its failure proved for every field.
