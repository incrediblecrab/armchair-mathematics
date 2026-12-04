REPORT: Neither `answer_P` nor `answer_notP` was proved. `WitnessProfile.notP_iff_uniformProfile` elaborated without local errors: `¬ P` is equivalent to finding one field \(F\) and one exponent \(a\) such that every Boolean sum of a verifier with at most \(m\) variables, degree \(m\) or less, and at most \(m\) gates has variable count, degree, and gate count at most \(m^a+a\).

Over `ZMod 2`, `DenseOutput.vp_of_small_cube_or_slack` also elaborated without local errors. For a verifier of degree \(D\) with \(r\) witness bits, its Boolean sum has degree at most \(k=\max(D-r,0)\). With \(v\) free variables, this gives a circuit of at most \(1+(v+1)^k(2k+2)\) gates. Consequently, a family is in VP if at every index either the witness cube is polynomially bounded or the degree slack is bounded by a fixed constant. The choice may vary by index.

The missing step is a polynomial circuit bound when neither estimate suffices. A concrete next target over `ZMod 2` is to compute the coefficient of \(y_1\cdots y_r\) after reducing the verifier modulo \(y_i^2-y_i\), without expanding the reduced polynomial. That coefficient is exactly the Boolean sum.

No run produced a clean build or axiom audit: supplied lemma l09 failed at `coeff d p` (use `p.coeff d`), and l11 failed downstream.
