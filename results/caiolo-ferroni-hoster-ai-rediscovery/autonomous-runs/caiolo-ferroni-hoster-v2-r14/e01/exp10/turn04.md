REPORT:

**No counterexample: every rank‑6 rational leg matroid in the proposed family has five distinct negative dual Chow zeros, for every choice of leg sizes and shift.** The exact computation also certified every leg-size tuple and shift at ranks 7 through 32. This rules out the proposed rank‑6 mechanism, not a counterexample to Conjecture 7.3 elsewhere.

Let \(e_j=e_j(n_1,\ldots,n_6)\) be the elementary symmetric functions. Counting flags at \(t=-1\) and applying Theorem 4.9 gives the baseline gamma vector
\[
(A_0,B_0,C_0)=
\bigl(e_5,\;5+4e_1+3e_2+2e_3+26e_5,\;
75+16e_1+3e_2+8e_3+43e_5\bigr).
\]
The count splits each flag at its first flat containing \(p\): before that point the flats are nested partial transversals; afterward they are determined by nested supports of whole legs. The same flag transform gives the loss \((1,52,136)\) per compatible transversal.

**Exact certificate.** At shift \(t\), put \((A,B,C)=(A_0,B_0,C_0)-Z(1,52,136)\) and \(g(y)=A+By+Cy^2\). Deleting any one coordinate of a compatible transversal determines the omitted coordinate from the sum \(t\). Summing the six resulting bounds gives \(6Z\le e_5\). Thus \(A,C>0\), while
\[
16g(-1/4)=55-9e_2-45e_5+56Z
\;\le\;55-9e_2-\tfrac{107}{3}e_5<0.
\]
So \(g\) has one root on each side of \(-1/4\), both strictly negative. In \(H^*(x)=(1+x)^5g\!\left(x/(1+x)^2\right)\), each gives two distinct negative reciprocal roots; the fifth root is \(-1\).

The finite scan covered **49,764** size-tuple/shift cases with \(2\le n_i\le9\), up to leg permutation. For six size‑2 legs, direct rational flat enumeration gave discriminant \(23{,}080{,}081\) at baseline and \(15{,}298{,}081\) at the central shift \(t=3\), where \(Z=20\). At each rank 7–32, the stronger all-size check used Propositions 4.6–4.7 to express the gamma polynomial as a nonnegative combination of generators and found common rational points of strictly alternating sign. No claim is made for ranks above 32.
