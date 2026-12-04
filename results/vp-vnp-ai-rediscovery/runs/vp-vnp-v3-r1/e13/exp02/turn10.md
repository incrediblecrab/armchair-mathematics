REPORT:

Neither `answer_P` nor `answer_notP` was proved. The Boolean multilinearization approach yields an exact criterion: **`VP F = VNP F` if and only if there is an exponent `a` such that every verifier of gate count, total degree, and variable count at most `m` has a Boolean multilinearization computable in `m^a + a` gates.** Turn 9 contains the joined Lean proof, with capstone:

```lean
theorem collapse_iff_tableProfile : VP F = VNP F ↔ TableProfile F :=
  collapse_iff_tableClosure.trans ⟨profile_of_closure, closure_of_profile⟩
```

**From collapse to small multilinearizations.** For an `s`-gate verifier \(q(x,y)\) with \(r\) witness bits, use the verifier
\[
q(x,y)\prod_{i=1}^r\big((1-y_i)(1-z_i)+y_i z_i\big).
\]
Its Boolean sum over \(y\) is the multilinear interpolant \(M_q(x,z)\): at a Boolean \(z\), only the summand \(y=z\) survives. The verifier uses at most \(s+16r+2\) gates, \(|V|+2r\) variables, and degree \(\deg q+2r\) or less. Thus collapse puts every such interpolant family in VP. To obtain **one exponent for all instances**, `worst_instance` chooses a verifier of maximum minimum interpolant cost at each budget \(m=n+1\). This maximum exists because direct enumeration gives the common integer upper bound \(2^m(17m+3)+1\). The chosen verifiers form a VP family with exponent one, so the VP exponent for their interpolants bounds every instance. Budget zero admits no verifier.

**From small multilinearizations to collapse.** Suppose \(M_q\) has an `s`-gate circuit. If \(2\ne0\) in \(F\), evaluation at \(z_i=1/2\) weights every Boolean assignment by \(2^{-r}\); multiplying by the scalar \(2^r\) recovers the sum in at most `s+2` gates. In characteristic two, each interpolation factor on the diagonal \(z_i=t\) is either \(t\) or \(1+t\). Both are monic, so \([t^r]M_q(x,t,\ldots,t)=\sum_e q(x,e)\). Keeping coefficients \(0,\ldots,r\) at each gate and convolving at multiplication gates costs at most \(sB(r)\), where \(B(r)=(r+1)(2(r+1)+1)\). No intermediate-degree bound is needed. A polynomial interpolant bound therefore gives polynomial circuits for every VNP family; Boolean specialization and summation do not increase its verifier’s degree bound.

**Restricted case.** `ML.conditioned` gives the explicit bound \(2^k(sB(r)+3)+1\) when fixing \(k\) designated bits makes every restricted output multilinear in the remaining \(r\) bits. Each restriction preserves the original gate budget and equals its own interpolant, so it can be decoded directly. Thus \(k=O(\log(m+2))\) cannot yield a hard family at verifier budget \(m\).

**Remaining obstruction.** The kernel gives a small *verifier* for \(M_q\), not a small circuit for it. Decoding the original \(q\) instead is invalid: for \(q(y)=y^2\) in characteristic two, the Boolean sum is \(1\), but \([t]t^2=0\). The reduction identifies the missing bound; it supplies neither a polynomial upper bound over one field nor a superpolynomial lower bound over every field.

**Verification status:** Turn 9 reported no errors in the new `ML` block, which contains no `sorry`. The full submission nevertheless exited 1: the supplied `l09` prefix used `coeff d p` where this Mathlib expects `p.coeff d`, and `l11` failed downstream. The reduction does not use either lemma. There was no clean whole-file build or axiom audit.
