REPORT:

**No counterexample.** Of the 512 masks, all 511 nonempty masks give rank-six matroids. Their exact maximum is
\[
\max_T\frac{4ac}{b^2}=\frac{2838866764800}{4938999931333}\approx 0.574785747,
\]
below both the one-form benchmark \(4/5\) and the failure threshold \(1\).

Exactly two masks attain the maximum: **504**, which retains \(A\ne0\), and **238**, which retains \(Q-A\ne0\). Swapping the two coordinate blocks exchanges them. Each gives a 243-point matroid with
\[
H^*(x)=7550400(1+x)^5+24038781x(1+x)^3+10997676x^2(1+x),
\qquad b^2-4ac=245715580484361.
\]

I enumerated all 56,632 ambient subspaces in 371 orbits, kept precisely the subspaces spanned by their retained points, and applied Propositions 4.6–4.7 using incidences across all ranks. Every nonempty mask had \(a,b,c>0\), and the smallest discriminant was \(342334384>0\). Thus every \(\Gamma\) had two distinct negative zeros; each lifts to a negative reciprocal pair for \(H^*\), with \(-1\) its fifth zero.

The best ratio rose with the number of retained fibers through six, then fell. The split slightly improved on the best \(Q\)-only mask over \(\mathbb F_3\) (\(0.574074584\)), but the winners depend on just one block. This rules out the entire H1 family as a source of counterexamples and is consistent with Conjecture 7.3.
