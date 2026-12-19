REPORT:

**No counterexample exists in affine \(G_2\) with \(J=\varnothing\) at coranks \(5\) through \(10\).** The exact two-edge query was empty at each corank. A separate check propagated positivity down covers and tested the stronger condition “positive defect anywhere above \(x\), but no positive upward reflection neighbor.” That query was also empty at each corank.

| Corank | Representative \((x,w)\) pairs | Zero bases with positivity above | Of these, no positive cover | No positive upward neighbor |
|---:|---:|---:|---:|---:|
| 5 | 7,626,456 | 4,456 | 0 | 0 |
| 6 | 9,955,183 | 5,213 | 0 | 0 |
| 7 | 12,208,645 | 5,273 | 88 | 0 |
| 8 | 14,347,646 | 5,127 | 44 | 0 |
| 9 | 16,360,239 | 4,846 | 81 | 0 |
| 10 | 18,243,504 | 4,472 | 40 | 0 |

**Why the search is exhaustive.** In fundamental coweight coordinates, write an alcove as \(t_{f\lambda}fg\), with \(f,g\) finite Weyl elements, \(\lambda=(A,B)\) dominant, and \(\lambda+g(p)\) strictly dominant for \(p=(1,1)/12\). Counting separating mirrors gives length \(10A+6B+\ell(f)-\ell(g)\). A descending reflection moves the translation vector along the segment joining it to its finite reflection image. Hence for \(x\le w\), the dominant displacement is \(\lambda_w-\lambda_x=i(2,-3)+j(-1,2)\) with \(i,j\ge0\). Its contribution to the length difference is \(2(i+j)\), and the finite-part correction has magnitude at most 12. Thus \(i+j\le11\) throughout the ten layers below any top.

Clipping each dominant **top** coordinate to \(\min(A,23)\), \(\min(B,23)\) preserves those layers. Dominance-wall tests are unchanged because each displacement coordinate is at most 22. For reflection incidence between dominant translations \(X\) and \(X+\eta\) with chamber orientations \(f,F\), first require the relative finite part to be a reflection \(r\). The remaining equation is
\[
(\beta F-\beta f)X=-\beta F\eta,\qquad \beta r=\beta.
\]
It suffices because the corresponding coroot is primitive. I enumerated the six mirror directions, both finite orientations, and all nonnegative coroot displacements of total height at most 11. Whenever this equation holds, every top coordinate with nonzero coefficient in the equation is at most **22**, including the possible displacement from the upper endpoint to the top. Thus clipping a larger coordinate to 23 can neither create nor destroy an edge. Relative lengths are unchanged, so chains of covers—and therefore Bruhat comparison—are preserved. The table counts the resulting **79,500 top representatives**, not a sample subject to a conjectural length cutoff.

**Off-ray near miss.** With \(0\) affine, \(1\) short, and \(2\) long, take
```text
w = 0121201212012120121201212012120121201212012121
x = 212012012012012012012012012012012012
```
The dominant translation of \(w\) is \((4,1)\). Independent reduced-subword enumeration gave \(|[e,w]|=2068\), \(\ell(w)=46\), \(\ell(x)=36\), and \(d_w(x)=46\). All six covers of \(x\) have degree 46. Its four remaining upward neighbors all rise three ranks: the mirrors \(\alpha_1=-1,2\) give degree 46, while \(\alpha_2=-7,1\) give degree **47**. Thus checking only covers would miss the defect, but checking all reflections detects it.

Across all six coranks, **every one of the 253 representative cover misses had a rise-three detector**. The proposed mechanism is ruled out at these coranks, including for arbitrarily large nonspherical tops. This supports the corrected lookup statement; it does not settle coranks above 10.
