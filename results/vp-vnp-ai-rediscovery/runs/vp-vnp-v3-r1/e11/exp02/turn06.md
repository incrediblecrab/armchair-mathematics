REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** Borchardt’s quotient gives the permanent after rowwise Taylor extraction, and \(t\) arbitrary rows admit a circuit with \(1+(2t+2)n^t\) gates. The obstruction is joint extraction: even when only Taylor orders **zero and one** are retained, a balanced row cut can require \(2^{n/2}\) separated terms. This rules out polynomial-size sharing *through such a cut*, not polynomial-size circuits in general.

**Row identity and exact checks.** Write \(u_{ij}=1/(a_i+b_j)\), and let
\[
A_i[m,j]=[w_i^m](a_i+b_j+w_i)^{-1}=(-u_{ij})^m u_{ij},
\qquad 0\le m<n.
\]
For distinct positive \(b_j\) and positive \(a_i\), this is a transposed Vandermonde on distinct nodes \(-u_{ij}\), scaled by nonzero column factors. Thus \(B_i=A_i^{-1}\) exists. The functional
\[
L_i(h)=\sum_{j,m}X_{ij}B_i[j,m]\,[w_i^m]h
\]
sends Cauchy entry \(k\) to \(X_{ik}\), by \(B_iA_i=1\). Each permutation term has exactly one factor from row \(i\), with all other factors independent of \(w_i\). Applying all the \(L_i\) therefore gives \(\operatorname{per}(X)\). For distinct \(a_i\), the Cauchy determinant is nonzero at the expansion point, so Borchardt’s quotient has the required Taylor expansion there.

With \(a_i=b_i=i\), \(1\le i\le n\), exact rational Bareiss condensation **on the quotient’s two determinants**, followed by truncated division and row contraction, matched all 27 coefficients for \(n=3\) and all 256 for \(n=4\). Exactly 6 and 24, respectively, were one; the rest were zero. For \(n=4\), the successive Bareiss tables contained \(16,9,4,1\) bordered minors, but the maximum number of nonzero jet entries in one minor grew as \(4,16,64,256\) in **both** determinants. Reusing the minors did not avoid materializing a dense jet in this computation.

**Circuit bound.** Group permutations by the column assignment \(c\) of the \(t\) arbitrary rows. Its weight is zero for a noninjection; otherwise it is the permanent of the fixed rows on the complementary columns. This is one rational constant gate, regardless of its cost to precompute. Each of the \(n^t\) terms needs that constant, \(t\) variable gates, \(t\) multiplications and one addition to an accumulator initialized at zero. The Lean result applies to *arbitrary rational* fixed rows, not just Cauchy rows. Its exact declaration and proof, using the turn-5 helpers, are:

```lean
theorem mixed_permanent_computes {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq I] [DecidableEq K] [DecidableEq J] (v : I → J → V) (d : K → J → ℚ) :
    Computes (∑ σ : ((I ⊕ K) ≃ J), C (∏ k : K, d k (σ (.inr k))) *
      ∏ i : I, (X (v i (σ (.inl i))) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  exact grouped_computes v (fun (σ : (I ⊕ K) ≃ J) i => σ (.inl i))
    (fun σ => ∏ k : K, d k (σ (.inr k)))
```

**Why first-order jets already obstruct separated sharing.** Here is an argument over \(\mathbb Q\), not formalized in Lean. Set \(n=2s\). Index rows and columns by pairs \((k,p)\), \(1\le k\le s\), \(p\in\{1,2\}\). Take distinct positive points within each list by setting \(a_{kp}=b_{kp}=pR^{2k}\) for an integer \(R\ge2\). Form the permanent’s Taylor coefficient tensor using only orders \(m_{kp}\in\{0,1\}\), and flatten it with the \(p=1\) row orders on one side and the \(p=2\) row orders on the other.

Scale each order-\(m\) entry from row \((k,p)\), column \((\ell,q)\), to
\[
\frac{(-1)^mR^{(2m+1)k+\ell}}
     {(pR^{2k}+qR^{2\ell})^{m+1}}.
\]
Every permutation uses each column once. Hence these scalings multiply the flattening only by a nonzero common factor and invertible diagonal factors on its two sides; they preserve rank. As \(R\to\infty\), off-block entries tend to zero: the net exponent is \(\ell-k<0\) for \(\ell<k\), and \((2m+1)(k-\ell)<0\) for \(\ell>k\). Within a block the entry is exactly \(D_p[m,q]=(-1)^m/(p+q)^{m+1}\).

Only permutations preserving every pair survive in the limit. The two permutations per pair give the block flattening
\[
D_1\begin{pmatrix}0&1\\1&0\end{pmatrix}D_2^{\mathsf T}.
\]
Each \(D_p\) is invertible by the two-node Vandermonde calculation above. The limiting flattening is the Kronecker product of \(s\) invertible blocks, so its determinant is nonzero. By convergence, the original flattening has rank \(2^s\) for every sufficiently large integer \(R\). Each term separated across this cut has rank at most one, proving the claimed bound.

For full jets of orders \(0,\ldots,n-1\), the cut rank is exactly \(\binom nt\): the invertible row transforms preserve rank, and the transformed permutation indicator splits by the image \(S\) of the first \(t\) rows. Each \(t\)-subset contributes one outer product, testing bijections onto \(S\) and \(S^c\) on the respective sides. Choosing one such assignment per subset on each side gives an identity submatrix.

**Lean status and remaining gap.** The proof texts of `borchardt_contract_coeff` (turn 2), `borchardt_row_left_inverse` and `borchardt_perm_indicator` (turn 3), and `mixed_permanent_computes` and `cut_diagonal` (turn 5) produced no errors in those declarations. No complete Lean run passed: the replayed library failed at `coeff d p` in l09 and downstream in l11. There is no end-to-end build or axiom audit. The separated-cut approach cannot deliver the desired polynomial bound; no recurrence allowing unrestricted interaction between the two row sets was established.
