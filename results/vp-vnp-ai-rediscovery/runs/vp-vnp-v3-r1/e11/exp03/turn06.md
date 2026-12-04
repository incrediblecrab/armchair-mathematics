REPORT:

Finite extensions preserve and reflect collapse: for every finite field extension \(L/K\), `VP L = VNP L ↔ VP K = VNP K`. Thus a finite-field counterexample to `P` exists **if and only if** one exists over some prime field \(\mathbb F_p\). Neither `answer_P` nor `answer_notP` follows: the reduction does not decide collapse over any prime field.

The turn-5 capstone elaborated with the following successful proof branch, using the preceding turn-5 lemmas:

```lean
theorem collapse_iff_of_finite_extension (K L : Type) [Field K] [Field L]
    [Algebra K L] [Module.Finite K L] : VP L = VNP L ↔ VP K = VNP K := by
  letI : NeZero (Module.finrank K L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  apply collapse_iff_of_finite_basis (I := Fin (Module.finrank K L))
  exact Module.finBasis K L
```

**Circuit bounds.** Fix a basis \(b_1,\ldots,b_d\), and let \(x_i\) extract the \(i\)-th coordinate coefficientwise. The product identity for *formal polynomials* is
\[
x_i(pq)=\sum_{j,k} C\bigl(x_i(b_jb_k)\bigr)\,x_j(p)x_k(q).
\]
Here \(x_i(b_jb_k)\) denotes the scalar coordinate. `rsCoord_tape` uses this identity to compile an \(s\)-gate circuit into **one shared tape** containing every output coordinate, of length at most \(s(4d^3+2d^2+3d)\). Previously computed coordinates remain available at each gate. In reverse, `rsMix_ok` reconstructs \(\sum_i C(b_i)\operatorname{lift}(p_i)\) from \(d\) circuits of size at most \(s\) using at most \(1+d(s+3)\) gates: one initial zero, then a lifted circuit, a constant, a multiplication and an addition per coordinate.

**Transfer.** Boolean substitutions use scalars in \(K\), so they commute with coefficient lifting and preserve the basis expansion. Coordinate extraction is additive; hence `rsCoord_boolean_sum` extracts the coordinate of a Boolean sum by summing that coordinate of the verifier. Extraction and reconstruction introduce no new monomials, and the fixed circuit overheads are absorbed into the prescribed \(n^a+a\) bounds, including at \(n=0,1\).

- If \(K\) collapses, each coordinate of an \(L\)-VNP family is in \(K\)-VNP and hence \(K\)-VP. There are only \(d\) coordinate families, so one polynomial bound suffices for all their circuits. Reconstruction puts the original family in \(L\)-VP.
- If \(L\) collapses, choose any basis index \(i\). For a \(K\)-VNP family \(f\), lift its verifier and multiply by \(b_i\). This witnesses \(b_i\operatorname{lift}(f)\in L\text{-VNP}=L\text{-VP}\). Circuit simulation extracts its \(i\)-th coordinate, exactly \(f\), in \(K\)-VP. No basis containing \(1\) is required.

**Verification status.** Every new declaration in the combined turn-5 block elaborated without `sorry` or a reported error. The full invocation nevertheless exited 1: the supplied `l09` uses `coeff d p` where this Mathlib expects `p.coeff d`, and `l11` failed downstream. The transfer proof uses neither lemma. There was no clean whole-file build or axiom audit.
