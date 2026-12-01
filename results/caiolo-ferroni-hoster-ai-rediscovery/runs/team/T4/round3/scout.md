I don’t know a pre-May-2026 counterexample. The literature gives useful exact reductions for all three searches: H1 has a short description of *exactly which flats disappear*, H2 is an interpolation between a Vámos polymatroid and a representable control, and H3’s histogram reduction has an independent proof via the matroid \(\mathcal G\)-invariant. None of these reductions establishes a failure of real-rootedness.

### H1 — Three subspaces and the \(D_4\) quiver

The relevant classification is Gabriel’s finite-type theorem (1972), applied to the three-legged quiver \(D_4\). For \(W\le A\oplus B\oplus C\), write \(K_i=\ker(\pi_i|_W)\). The indecomposable kernel configurations are a one-dimensional space with a specified membership pattern in the three kernels, and a two-dimensional space with the three kernels three distinct lines. The one-dimensional pattern “in all three” is excluded by joint injectivity. This description works over \(\mathbf F_2\): its projective line already has the required three points. Thus there are no field-dependent orbit parameters to enumerate.

Ringel’s Hall-polynomial theory for Dynkin quivers is the symbolic counting tool. In the proposed Hom matrix, the normalized upper entry is \(\#\mathrm{Mono}(T,U)/|\mathrm{Aut}(T)|\). Use diagrams whose outer spaces are the projection images: then a subdiagram of type \(T\) is determined by its central subspace. Factor through images **before** filtering for flats, since an image need not pass the flat test.

There is also a direct check on the deletion calculation. Put \(D=W\cap C=K_A\cap K_B\). The full triangle spans \(W\) iff \(K_A+K_B+K_C=W\); the control retaining just \(A\oplus C\) and \(B\oplus C\) spans it iff \(K_A+K_B=W\). If \(K_A>D\), then \(K_A\setminus D\) still spans \(K_A\): for \(v\in K_A\setminus D\) and \(d\in D\), both \(v\) and \(v+d\) survive. The same holds for \(K_B\). Consequently, **a full-triangle flat is lost on deleting \(\mathrm{PG}(C)\) exactly when \(K_A=K_B=D\ne0\)**. Such a flat is \(D\oplus W_0\), where \(W_0\le A\oplus B\) is the graph of an isomorphism between subspaces of \(A\) and \(B\). For block dimensions \((a,b,c)\), the exact number lost with \(\dim D=e\) and \(\dim W_0=u\) is therefore
\[
{c\brack e}_q\,{a\brack u}_q\,{b\brack u}_q\,|\mathrm{GL}_u(q)|,\qquad e>0.
\]
For the rank-7 truncation, use this check only at \(e+u\le6\); the top is adjoined separately.

### H2 — A Vámos interpolation with polynomial flag counts

Helgason’s natural-matroid construction (1974), treated explicitly by Bonin, Chun and Fife in *The natural matroid of an integer polymatroid*, gives the stated minimum rank formula. A useful decomposition is
\[
p_{k,j}=(k-j)p_{1,0}+j p_{1,1}.
\]
Here \(p_{1,1}\) is the rank function of the Vámos matroid **on unions of its four distinguished pairs**. The control \(p_{1,0}\) is the sum of the rank functions of \(U_{1,4}\) and \(U_{3,4}\). This proves polymatroidality throughout the interpolation. It also gives a linear-subspace model for the control: take four planes sharing a line, with quotient directions representing \(U_{3,4}\), and take \(k\) direct-sum copies. In Ingleton’s inequality (1971), the five-pair side is \(15k\) and the other side is \(15k+j\). Since the natural matroid recovers \(p\) on block unions, every \(j>0\) case is genuinely nonrepresentable.

**The flat types are independent of \(z\), not just eventually stable.** Once a subset contains \(2k\) elements of block \(i\), a minimizing set in the rank formula can be chosen to include \(i\): adding that block costs at most \(2k\) in polymatroid rank. Hence the flatness test uses only counts \(0,\ldots,2k-1\) and a “whole block” symbol, even at \(z=0\). All size dependence enters through whole-to-partial incidences \(\binom{2k+z}{a_i}\). Thus every flag count, and hence every gamma coefficient, is a polynomial in \(z\) on the **entire** ray. For a promising ray, fixed rational separators can be certified by exact univariate sign tests in \(z\), rather than by extrapolating roots from samples.

### H3 — Catenary data and rank-three linear-space generation

Derksen’s \(\mathcal G\)-invariant (2009) and Bonin–Kung’s *The \(\mathcal G\)-invariant and catenary data of a matroid* (2018) give an independent route to the additive formula. In a simple rank-3 matroid every maximal flag is a point on a line. Its size increments are \((0,1,s-1,n-s)\), with multiplicity exactly \(s h_s\), **including** ordinary lines, where
\[
h_2=\binom n2-\sum_{s\ge3}\binom s2h_s.
\]
Catenary data and \(\mathcal G\)-coordinates are related linearly; duality reverses and complements each permutation rank sequence. Partial flag counts are also linear in catenary data: within each gap of a partial flag, refine by repeatedly choosing a uniform element of the upper flat outside the current flat and taking closure. The probability of each maximal refinement depends only on its flat sizes, and the probabilities sum to one. Thus the dual’s flag counts, and its \(G\), are affine-linear in the nonordinary \(h_s\). Evaluating at the uniform and one-line cases gives precisely the proposed corrections. No representability assumption is needed.

For realization, Barakat, Behrends, Jefferson, Kühne and Leuner (2021), *On the generation of rank 3 simple matroids with an application to Terao’s freeness conjecture*, is particularly relevant. Their generation methods are useful here; their freeness application uses characteristic-polynomial restrictions, so its output should not be assumed exhaustive for this search. Before constructing subsets, two cheap necessary tests are the de Bruijn–Erdős linear-space bound (1948), \(\sum_{s\ge2}h_s\ge n\), and the pointwise incidence equations \(\sum_{L\ni e}(|L|-1)=n-1\). For a surviving histogram, prescribing the large lines with pairwise intersection at most one and filling uncovered pairs by ordinary lines is an exact realization test. Keep the \(s=n-1\) near-pencil case: its dual has a loop, not an invalid lattice of flats.

For certification, the smaller polynomial \(G\) suffices during screening. Each negative root \(y\) gives two negative reciprocal roots of \(H^*\) via \(yx^2+(2y-1)x+y=0\); a degree drop in \(G\) contributes roots at \(-1\), not a failure. A negative cubic discriminant or a deficient square-free Sturm count at a **realized finite parameter** is decisive. I have no such parameter from the literature, so the conjecture remains a live possibility.
