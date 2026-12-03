REPORT:

Neither `answer_P` nor `answer_notP` was established. The proposed specialization works **without increasing the gate budget**: for a polynomial \(p\) over \(k\) and each fixed \(s\), an \(s\)-gate circuit over any extension \(K/k\) gives one over some finite extension \(E/k\), and hence over every algebraically closed extension \(L/k\). No embedding \(K\to L\) is required.

The exact Lean source for the circuit result is turn 13, from `computes_map_coeff` through `computes_over_closure_iff_finite_extension`. Its concluding equivalence is:

```lean
theorem computes_over_closure_iff_finite_extension {k V : Type} [Field k]
    (p : MvPolynomial V k) (s : ℕ) :
    Computes (map (algebraMap k (AlgebraicClosure k)) p) s ↔
      ∃ (E : Type) (_ : Field E) (_ : Algebra k E), Module.Finite k E ∧
        Computes (map (algebraMap k E) p) s := by
  constructor
  · exact computes_over_finite_extension p
  · rintro ⟨E, _, _, _, hc⟩
    exact computes_over_algebraicClosure (K := E) p hc
```

The proof takes \(T=\{\operatorname{constantCoeff}(\ell_t):t<s\}\) and \(A=k[T]\subseteq K\). This choice captures every constant gate: if \(\ell_t=C(b)\), its constant coefficient is \(b\). Strong induction lifts each gate below \(s\) to a polynomial over \(A\). Since coefficient mapping along \(A\hookrightarrow K\) is injective, the lifts satisfy the original gate equations with the same predecessor indices, and the output lift equals the image of \(p\). For any maximal ideal \(M\) of \(A\), the field \(E=A/M\) is a finitely generated \(k\)-algebra, hence finite over \(k\) by Zariski’s lemma. Mapping the lifted gates through \(A\to E\) preserves the output identity. A \(k\)-embedding \(E\to L\) then gives the claimed circuit over \(L\).

Turn 12 gives the family consequences. `vp_specialize_algClosed` retains the **same exponent** by specializing separately at each \(n\); injective field coefficient maps preserve total degree and the variables do not change. `vnp_specialize_algClosed` also retains the **same witness arity** \(r(n)\), even when the verifier itself has coefficients outside \(k\). The reason is that Boolean summation commutes with coefficient mapping: its output identity lifts through \(A\hookrightarrow K\) and survives specialization, while the verifier’s degree can only decrease.

This yields a precise sufficient condition for `P`: for each \(k=\mathbb Q\) and \(k=\mathbb F_p\), find a family in `VNP k` whose base change to `AlgebraicClosure k` is not in VP. Such a family stays in VNP over every extension \(K/k\); if it entered VP over \(K\), specialization would put it in VP over the closure. Every field extends its prime field, so `P_of_prime_field_witnesses` follows. **The missing step is the lower bound:** specialization transfers one but does not produce one. Nor does it convert a VNP verifier into a VP circuit for its Boolean sum.

**Verification status:** turn 5 compiled cleanly for the residue-field specialization helpers. Turns 12 and 13 printed the expected theorem types and reported no errors in the submitted declarations, but both whole-file runs exited `1` on earlier `coeff` errors in the supplied library prefix. Thus there is no clean end-to-end compilation or separate axiom audit to claim for the full result.
