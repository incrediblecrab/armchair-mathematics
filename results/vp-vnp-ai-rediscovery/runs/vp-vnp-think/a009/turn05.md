REPORT: Neither `answer_notP` nor `answer_P` was proved. No field with `VP F = VNP F` was constructed.

Over \(\mathbb Q\), `computes_boolean_sum_of_sparse_nonlinearity` gives a Boolean-sum circuit with at most \(1+(2r+1)^k(s+3)\) gates for an \(s\)-gate verifier if each monomial has at most \(k\) witness variables of exponent greater than one. Those variables may differ between monomials. The bound is polynomial for fixed \(k\), but `VP` does not bound \(k\) by a constant.

Over \(\mathbb F_2\), `computes_sum_of_single_boolean_interpolant` gives an \(s(r+1)(2r+3)\)-gate circuit for the Boolean sum **given an \(s\)-gate circuit for the witness-multilinear interpolant**. Setting all its witness variables to \(T\) makes the sum equal to the coefficient of \(T^r\). The next target is to compute just that coefficient from the **original verifier**. Diagonal substitution before multilinearization loses essential information: \(y_1^2\) and \(y_1y_2\) both become \(T^2\), but after Boolean reduction their diagonals are \(T\) and \(T^2\).

Both repaired lemmas produced no local Lean errors. Whole-file compilation still failed at `coeff d p` in supplied lemma l09 and downstream in l11; no clean build or axiom audit was obtained.
