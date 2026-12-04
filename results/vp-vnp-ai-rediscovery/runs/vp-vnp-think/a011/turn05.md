REPORT: Neither `answer_notP` nor `answer_P` was proved. No field with `VP F = VNP F` was constructed.

Over any field of characteristic two, `computes_boolean_sum_of_scoped_gates` gives an `s+1`-gate circuit for the Boolean sum of an `s`-gate verifier when each multiplication either squares a gate or combines gates with disjoint witness scopes. Additions may have overlapping scopes. Separately, `sparse_nonlinearity_boolean_sum_char_two` recovers the sum as a univariate coefficient with polynomially many verifier evaluations when each monomial has at most a fixed number of witness variables of exponent greater than one. Neither restriction follows from `VP`.

The gap is multiplication of distinct gates sharing witnesses. Over `ZMod 2`, for example, `y` and `1+y` each sum to one on a Boolean bit, but their product sums to zero. A next step is to condition both factors on their shared bits and find a polynomial-size circuit for the sum of those conditional products without enumerating every assignment.

Both lemmas produced no local Lean errors. Whole-file compilation failed in supplied lemma l09 at `coeff d p` (the pinned API uses `p.coeff d`) and downstream in l11, so there was no clean build or axiom audit.
