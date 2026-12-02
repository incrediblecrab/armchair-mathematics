I know of **no pre-paper counterexample** to Conjecture 1.2. The most useful classical tools here are Gessel’s determinant for generating exact search windows, the Tracy–Widom formula for choosing where to search, and the hook-length formula for independently checking a right-tail candidate.

1. **Moderate rows: Gessel’s Bessel determinant (1990).** Put \(D_0(z)=1\) and \(D_k(z)=\det(I_{i-j}(2z))_{1\le i,j\le k}\), where \(I_m\) is the modified Bessel function. Gessel’s identity counts permutations with LIS length *at most* \(k\), so the exact input to \(L\) is
   \[
   P_{n,k}=(n!)^2[z^{2n}]\bigl(D_k(z)-D_{k-1}(z)\bigr).
   \]
   This gives a way to reconstruct a candidate’s radius-\(s\) window without relying on a probability table. The proposed stopping rule is sound and can be sharpened: if a positive row has every \(q_i\le1/r\), the displayed recurrence in the question gives \(q'_i\le1/(r-1)^2\). Thus any \(r\ge(3+\sqrt5)/2\) is preserved. The choice \(r=3\) makes the certificate a simple integer comparison.

2. **Scaling window: Tracy–Widom’s Painlevé II formula and the Baik–Deift–Johansson limit (1999).** For the GUE limit \(F_2\), its density satisfies \(g(t)=F_2(t)\int_t^\infty u(v)^2\,dv\), where \(u''=tu+2u^3\) is the Hastings–McLeod solution. This lets one evaluate \(T(g)=(g')^2-gg''\) and its iterates by differentiation rather than by subtracting nearly equal sampled products. A negative region of \(T^s(g)\) would suggest **which scaled sites** to check in the paired rows. The BDJ distributional limit alone does not control iterated lattice differences, so it cannot certify a negative entry.

3. **Right tail: split off the first row in Robinson–Schensted and the Frame–Robinson–Thrall hook-length formula.** With \(d=n-k\), these give the independent, positive-summand identity
   \[
   P_{n,k}=\binom nd^2
   \sum_{\substack{\mu\vdash d\\\mu_1\le k}}(f^\mu)^2
   \prod_{j=1}^{\mu_1}
   \left(\frac{k-j+1}{k-j+1+\mu'_j}\right)^2 .
   \]
   Here \(f^\mu\) counts standard Young tableaux: the hooks below the first row of \((k,\mu)\) are unchanged, and the hook in its first row and column \(j\) gains \(\mu'_j\). This is a practical small-\(d\) check on the alternating single sum. It also exposes exactly what the curvature proxy omits: \(n!b_k=\binom nd^2d!\), so \(P_{n,k}/(n!b_k)\) is the Plancherel average of the displayed product, taking it as zero when \(\mu_1>k\). The proxy’s weakest site need not be the exact row’s weakest site.

None of these results supplies a negative iterate. For a candidate \((n,k,s)\), the decisive evidence remains the exact original window and its depth-\((s-1)\) neighboring triple \(A,B,C\) with \(B^2<AC\).
