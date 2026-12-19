**I know of no explicit counterexample.** The positive gaps reported in the prompt favor Chen’s inequality at the tested points. None of the three proposed signals is itself a negative gap. From the classical literature, I’d use the following exact tests; I have not run the proposed ranges.

1. **Charlier sign change: use Gessel’s determinant as an independent count.** Write \(b_j(t)=\sum_{q\ge0}t^{2q+|j|}/(q!(q+|j|)!)\) and \(B_w(t)=\det[b_{i-j}(t)]_{i,j=1}^w\), with \(B_0=1\). Gessel’s bounded-increasing-subsequence identity (1990) gives
   \[
   P_{n,k}=(n!)^2[t^{2n}]\bigl(B_k(t)-B_{k-1}(t)\bigr).
   \]
   This checks a candidate without using the Charlier approximation or the Toda recurrence. The excerpt omits (3.14), so I would not infer the first sign-change index from a remembered Charlier normalization. For CRT, a modulus greater than \(n!\) uniquely recovers each **count** in \([0,n!]\); reconstruct the counts before taking the signed gap. A useful exact check is \(P_{n,2}=\frac1{n+1}\binom{2n}{n}-1\) for \(n\ge2\), from the two-row tableaux.

2. **Collision dip: Gordon’s bounded-height tableau determinants give a second route to \(I_k\).** Under Robinson–Schensted, involutions correspond to single standard tableaux, while arbitrary permutations correspond to pairs of the same shape. Transposition exchanges height and width. Thus if \(T_h(t)\) is the exponential generating function for single tableaux of width at most \(h\), the classical Gordon identities give
   \[
   T_{2d}(t)=\det[b_{i-j}(t)+b_{i+j-1}(t)]_{i,j=1}^d,\qquad
   T_{2d+1}(t)=e^t\det[b_{i-j}(t)-b_{i+j}(t)]_{i,j=1}^d.
   \]
   At fixed \(n\), \(I_k=n![t^n](T_k-T_{k-1})\). Together with Gessel’s formula, this tests the collision hypothesis **without enumerating partitions** and independently checks a hook-length pass. The distinction matters: a collision ratio below \(1\) indicates a dip, but it must fall below \((I_{k-1}I_{k+1}/I_k^2)^2\) to disprove Chen.

3. **Conditioning: use the same determinant before coefficient extraction.** The full unnormalized Poissonized mass at width \(j\) is exactly \((B_j-B_{j-1})(\sqrt n)\). If \(Q_j\) is the proposed sum through \(M\) and \(E\) its stated tail bound, then
   \[
   \frac{Q_k^2}{(Q_{k-1}+E)(Q_{k+1}+E)}
   \]
   is a rational **lower** bound on the Poissonized curvature ratio. If the exact fixed-size ratio is below that bound, conditioning has demonstrably reduced curvature. This establishes more than an \(L_k=1\) crossing, which compares *sizes* at one width rather than *widths* at one size. It still yields a counterexample only if the fixed-size ratio is below \(1\).
