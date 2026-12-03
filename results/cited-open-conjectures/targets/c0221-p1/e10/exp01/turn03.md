REPORT:

**The extra hit is dependent over \(\mathbb Q(q)\).** In degree 21 for \(S_8\), alternating separately in the two four-variable blocks, the hit rank is exactly **217** and the harmonic dimension is **7**, both classically and formally. Appending \(P_{q,1}^{9}\Delta(A)\Delta(B)\) destroys no harmonic. This rules out the proposed counterexample, not counterexamples elsewhere.

The prescribed \(224\times218\) word matrix gave the following exact modular results. The minor uses all 217 truncated columns and the lexicographically first independent rows, ordered by exponent pair.

| \(q\bmod 1009\) | Truncated rank | Augmented rank | \(217\)-minor mod 1009 |
|---:|---:|---:|---:|
| 0 | 217 | 217 | 461 |
| 1 | 217 | 217 | 636 |
| 2 | 217 | 217 | 893 |

**Formal upper-rank certificate.** I computed the annihilator of *all* degree-21 hits in dual alternant coordinates, without capping exponents. Splitting by block swap gives two pencils \(A+qB\). Their rows are indexed by \(1\le k\le9\) and source alternant pairs of degree \(21-k\); larger \(k\) have no source. Each row uses the signed raise \(a\mapsto a+k\) with weight \(1+qa\), identifying swapped target pairs with the indicated sign.

| Swap sign | Pencil shape | Classical rank \(r\) | Independent formal lifts |
|---|---:|---:|---:|
| \(+\) | \(193\times112\) | 109 | 3 |
| \(-\) | \(181\times112\) | 108 | 4 |

For reproducibility, order pairs lexicographically, retain the representative \(a\le b\) (strict for swap-minus), and order source rows by \(k\) then pair. Eliminate \(A\bmod1009\) left to right, swapping the first available nonzero row into each pivot position. For pivot rows \(R\) in pivot order and columns \(C\), the minors \(W=A_{R,C}\) have residues **729** and **600**, respectively. Set \(N=hW^{-1}\), with \(h=2520,1680\) respectively. On the free coordinates \(F\), set \(H_F=hI\), \(H_C=-NA_{R,F}\), and define
\[
U=-N(BH)_R,\qquad T=-NB_{R,C},\qquad L=A_{:,C}T+hB_{:,C}.
\]
Exact integer arithmetic gave \(AH=0\), \(hBH+A_{:,C}U=0\), and \(LT^jU=0\) for every \(0\le j<r\) in both pencils. Cayley–Hamilton extends the last identity to all \(j\). Thus adding \(q(hI-qT)^{-1}U\) on the pivot coordinates of \(H\) gives formal kernel vectors whose free coordinates remain \(hI\).

These seven independent annihilators bound the full formal hit rank by \(224-7=217\). The truncated minor attains that bound, so the appended column is already in the truncated span.
