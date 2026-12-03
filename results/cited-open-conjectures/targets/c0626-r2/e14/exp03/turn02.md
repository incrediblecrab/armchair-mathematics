REPORT:

**No counterexample.** For every dyadic \(q\ge8\), the proposed sequence in \(H=C_q^3\oplus C_2^2\) has the required test length \(6q-1\), but it contains a \(3q\)-term zero sum: from the zero-coordinate fiber, take \(m-1=3q/4\) copies of each of the four tags. This certificate works even after any odd redistribution of the \(3q+4\) terms in that fiber: omit one copy of each tag, leaving every tag multiplicity even.

The exact indexed count for the balanced family is
\[
N_{3q}=4\binom m4+6\binom m2^2+m^4,\qquad m=3q/4+1.
\]
Indeed, the three nonzero-coordinate fibers have sizes \(q-2,q-2,q-1\), so a zero sum cannot use any of them. The four omissions at zero must have four equal tags, two equal pairs, or one of each. For \(q=8,16,32,64,128\), this gives respectively **5,187; 67,925; 981,225; 14,910,161; 232,458,657**. An independent indexed subset DP on all 47 terms at \(q=8\) gave \(N_8=777{,}777\) and \(N_{24}=5{,}187\).

**The carry collision is real.** Exhausting the six-subsets of the thirteen residual classes gave exactly 48 quotient-zero subsets, all with divided carry \((1,1,0)\). This holds uniformly: the residual lifts do not change with \(q\). With \(d=q/2\), the divided pair sequence has only \(d-3\) copies each of \(e_1,e_2\), so it cannot supply the required negative carry \((d-1,d-1,0)\). Yet it has exactly \(3d\) zero pairs, which already give a \(3q\)-sum without using any residual class.

The balanced count grows as \((27/32)q^4\). Exact symbolic expansion confirmed that \(27/32\) is the minimum **leading coefficient** under odd redistributions, not necessarily the finite-\(q\) minimum: at \(q=8\), exhaustive minimization gave \(4{,}995\) at \((1,9,9,9)\). Thus thirteen classes defeat this six-term repair method, but the proposed family is ruled out as a refutation of the conjecture.
