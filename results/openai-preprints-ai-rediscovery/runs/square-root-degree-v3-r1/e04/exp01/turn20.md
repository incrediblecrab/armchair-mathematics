REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The fixed-point search excludes every Boolean gate with at most four nonzero Fourier coefficients, in arbitrary arity and for arbitrary nonnegative weights.** It also excludes an unweighted fixed-point witness of degree three, using the unbiased cubic bound from the research log. No quartic witness was certified.

**Fixed-point bound.** Write \(m=1-2p\), let \(E_m\) denote expectation under independent spins of mean \(m\), and put
\[
g_i=\sum_{S\ni i}\widehat f(S)m^{|S|-1}.
\]
These are the separate coordinate derivatives, not the derivative of the diagonal response. Fourier reconstruction and independence give
\[
E_m f=\sum_S\widehat f(S)m^{|S|},\qquad
E_m[f(X)(X_i-m)]=(1-m^2)g_i.
\]
At an interior fixed point \(E_m f=m\), the centered variables \(X_i-m\) are orthogonal with squared norm \(1-m^2\). Since \(f^2=1\), expanding
\[
E_m\!\left[\left(f-m-\sum_i g_i(X_i-m)\right)^2\right]
=(1-m^2)\left(1-\sum_i g_i^2\right)
\]
proves \(\sum_i g_i^2\le1\). Consequently, if a single nonzero Fourier mask \(S\) contains every coordinate with \(g_i\ne0\), Cauchy–Schwarz gives \((\sum_i |g_i|r_i)^2\le\sum_{i\in S}r_i^2\le M(r)\). The limitation is important: without such a mask, Bessel alone only bounds the objective by the cost of the **union**.

**Why four Fourier terms cannot witness a violation.** For any two distinct nonzero masks \(A,B\), their product contributes to the \(A\mathbin\triangle B\) coefficient of \(f^2=1\). Cancellation requires another pair with the same symmetric difference, disjoint from the first *as a pair of masks*. This rules out spectra of size two or three. With four terms, it forces \(D=A\triangle B\triangle C\). Applying cancellation to all three pairings shows that the four coefficients have equal magnitude and negative sign product; Parseval makes the magnitude \(1/2\). A one-term spectrum is already covered by the single-mask bound.

It suffices to consider \(m\ge0\), since replacing \(f(x)\) by \(-f(-x)\) preserves the masks and absolute gains while reversing the fixed bias. At \(m=0\) only singleton masks contribute. If there are at most two, their gains sum to at most one. If there are three, their symmetric difference is the fourth mask and contains all three. Four distinct singletons cannot have empty symmetric difference.

For \(0<m<1\), there are two cases:

1. **No empty mask.** A sole positive term gives \(2E_m f\le m<2m\). Otherwise write \(A,B,C\) for the positive masks and \(D\) for the negative one. If \(D\) covers all relevant coordinates, use the single-mask bound. Otherwise a relevant coordinate missing from \(D\) occurs twice among \(A,B,C\), so \(|D|+2\le |A|+|B|+|C|\). Write the four sizes as \(a+1,b+1,c+1,d+1\). Dividing the fixed-point equation by \(m\) gives
   \[
   x+y+z-2=m^d\ge xyz,\qquad (x,y,z)=(m^a,m^b,m^c).
   \]
   But \(xyz-(x+y+z-2)=(1-x)(1-y)+(1-xy)(1-z)\), strictly positive if two of \(x,y,z\) are below one, after relabeling. Thus at least two positive masks, say \(A,B\), are singletons. The fixed-point equation now forces \(|C|=|D|\). Outside \(A\cup B\), the \(C,D\) derivative contributions cancel. On \(A\cup B\) the derivatives are nonnegative, and their sum is one because the equal-cardinality \(C,D\) contributions cancel in the sum. The weighted gain is therefore at most \(\max_{i\in A\cup B}r_i\le\sqrt{M(r)}\).

2. **An empty mask.** The other masks are \(X\cup Y,Y\cup Z,Z\cup X\) for disjoint blocks. If a block is empty there is a covering mask. Otherwise write \(x=m^{|X|},y=m^{|Y|},z=m^{|Z|}\). A sole positive nonconstant term cannot give a fixed point, and a sole negative constant gives \(2E_m f\le-1+3m^2<2m\). Up to permutation the remaining fixed-point equations are
   \[
   2m=1-xy-yz-zx,\qquad 2m=1-xy+yz+zx.
   \]
   The Lean lemmas `all_negative_bound` and `negative_xy_bound` prove \(\sum_i g_i^2\le1/2\) in these two cases for **all** positive block sizes. For example, in the second case the contribution from \(X\) is \(|X|[m^{|X|-1}(z-y)/2]^2\). Each coordinate belongs to two of the three pair masks, hence \(2\sum_i r_i^2\le3M(r)\). Cauchy–Schwarz gives the strict-margin bound \((\sum_i |g_i|r_i)^2\le3M(r)/4\).

**Exact computational results.**

| Gates | Fixed-point result |
|---|---|
| Five relevant inputs, degree three | All 198 classes up to input permutation and input/output negation, with orientations restored: 10,838 isolated-root cases and 234 identity-response cases. **No weighted violation.** The unweighted gain is at most \(17393796005/10749957124<13/8\). |
| Six relevant inputs, degree three | All 322 classes: 37,980 isolated-root cases and 546 identity-response cases. The exact maximum unweighted gain is \(3/2\). The weighted search was numerical only. |
| Degree three, arbitrary arity | Using the logged unbiased cubic bound \(3/2\), the two-group enumeration gave an unweighted upper bound \(5/3<\sqrt3\) over 83,338 admissible grouped responses. This is an upper bound, not an asserted attained value. |
| Degree four, at most seven inputs | Exact unweighted upper bounds were \(<17/10\) at five inputs, \(15/8\) at six, and \(<99/50\) at seven. Padding covers smaller arities. |

For the five-input weighted result, each coordinate derivative was retained as a separate quadratic. Rational root intervals and quadratic Bernstein control vectors bounded the entire interval, including subdivisions for identity responses. The certificates used either a covering mask or rational mask mixtures with inclusion probabilities \(q_i\) satisfying \(\sum_{q_i>0}g_i^2/q_i\le1\) and zero gains wherever \(q_i=0\). Floating-point optimization proposed mixtures; exact arithmetic checked them.

For the arbitrary-arity cubic computation, twelve inputs suffice: each relevant derivative is a nonzero polynomial of degree at most two, so it is nonzero on at least a quarter of the cube. This follows by fixing all variables outside a highest-degree monomial: its coefficient survives, so at least one assignment on the monomial is nonzero. Total influence is at most three by Parseval. Group the padded inputs by derivative sign. The bivariate cubic response is determined by its four edge polynomials, since a difference vanishing on all four edges is divisible by \(s(1-s)t(1-t)\). Turn 7 enumerated these edge data, imposed the unbiased bound and layer-count constraints, and bounded the **difference** of the two partial derivatives at every interior diagonal fixed point.

**Lean status and remaining gap.** The exact reusable Lean texts are the complete `FixedParityTriangle` block in Turn 13 and `FixedFourMasks` block in Turn 16; both exited successfully without `sorry`. Turn 19 elaborated `FixedResponse.fourier_reconstruct`, `fixed_response_formula`, `slope_score`, and `fixed_bessel` without errors. The full Turn 19 block **did not compile**: the final `fixed_one_mask` wrapper had a `|*` tokenization error. The four-mask classification above combines the checked component lemmas mathematically; it was not submitted as one end-to-end Lean theorem.

The first quartic relaxation exceeded two at eight inputs, but all 662 strict hits produced greedy tables of actual degree **seven**, not four. The subsequent floating-point LP search supplied neither a realizable hit nor an exact exclusion. Thus four-term spectra are exhausted for this attack, but weighted gates with larger spectra remain open; the missing step is a realizable strict gain or a bound by \(M(r)\) when no single mask covers the derivatives.
