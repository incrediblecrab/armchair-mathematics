REPORT: Neither `answer_notP` nor `answer_P` was proved. No field with `VP F = VNP F` was constructed.

Two lemmas over `ZMod 2` elaborated without local errors. `fold_witness_orbits_char_two` reduces a verifier invariant under a witness permutation of power-of-two order to one witness bit per orbit, preserving the Boolean sum without increasing gate count or degree. `OddFiber.computes_of_odd_fibers` gives a circuit of at most `1 + M * (s + 1)` gates, where `s` is the verifier size and `M` counts distinct specialization polynomials occurring an odd number of times.

Neither bound guarantees collapse. For example, `∑ i, xᵢ yᵢ` has `2^r` distinct specializations, each occurring once, and no nonidentity witness permutation preserves it. Yet for `r ≥ 2` its Boolean sum is zero: each `xᵢ` occurs `2^(r−1)` times. The missing step is to exploit cancellation **between distinct specializations** at polynomial circuit cost. A concrete next target is a polynomial-width, polynomial-length transfer representation with polynomial-size entries for a VNP-complete Boolean sum over `ZMod 2`.

No whole-file build or axiom audit passed. The transfer attempt needs `pathWeight` marked `noncomputable`; that repair was not tested. The supplied library also fails at `coeff d p` in l09 (the pinned API uses `p.coeff d`), with l11 failing downstream.
