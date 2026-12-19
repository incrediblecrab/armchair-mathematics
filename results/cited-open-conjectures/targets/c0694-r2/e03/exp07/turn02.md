REPORT:

**Every affine-normalized additive slot table at \(n=25\) fails.** The increasing-message test can pass, but every table produces two distinct even centers with a common transposition neighbor. This rules out the hypothesis, not an unrestricted tiling of \(S_{25}\).

The certificate uses only messages beginning with \(0,1\), so normalization leaves them unchanged. Using zero-based indices, form these 401 residues modulo 300:
\[
0,\qquad D_{s,a}=W[2,a]+W[s,2]-W[s,a]-W[2,2],
\qquad 3\le s,a\le22.
\]
Two must agree. In the difference of any two distinct indexed forms, cancel common terms. The positive and negative entries then describe two assignments of the **same values to the same positions**. Exact enumeration of all \(\binom{401}{2}=80{,}200\) pairs gave:

| Pair of forms | Count | Assignments differ by |
|---|---:|---|
| One form is zero, or the two share \(s\) or \(a\) | 8,000 | A transposition |
| Different \(s\) and different \(a\) | 72,200 | A 3-cycle |

For example, in the second row, \(D_{s,a}-D_{t,b}\) compares the assignments \((a,2,b)\) and \((b,a,2)\) at positions \((2,s,t)\). Complete both assignments identically on the unused positions. For the pair of equal residues, the resulting messages have equal rank, hence identical unordered marker slots. A 3-cycle preserves parity, so the two even centers differ by that 3-cycle alone. A transposition reverses parity, so the marker order also reverses and the centers differ by two disjoint transpositions. Either difference is a product of two distinct transpositions, violating uniqueness.

The seed-64 table illustrates why the local filter misses this: it attained **254 distinct ranks on all 254 test messages**, but its 401 forms took only 218 residues, with 259 equal pairs. One collision had rank 228 and zero-based marker slots \((12,19)\). Its centers satisfied \(f=(2\,10)(12\,19)e\), giving the explicit duplicate factorization \((2\,10)e=(12\,19)f\). **No counterexample to the conjecture was found.**
