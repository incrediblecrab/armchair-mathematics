REPORT:

**No counterexample in the tested family.** For \(G(3,5)\) with ordered residues \((0,0,0,1,2)\), classical and formal nullities agree in every trivial and sign \(S_3\) block at \(N=15,18\) for shapes with 3–5 parts. The hypothesis correctly predicts that cancellation between shells is necessary, but not that it fails to lift: **every classical harmonic in the nine nonzero kernels requires cross-shell cancellation, and every one lifts.**

Of 414 blocks, 38 had empty source and 367 had full column rank at \(q=0\) modulo 65537, hence also over \(\mathbb Q(q)\). The remaining nine were all sign blocks. Their exact results follow; nullities are shape multiplicities, and the minor is a classical rank-sized pivot determinant modulo 65537.

| Shape | Rows × columns | Classical rank | Classical = formal nullity | Lift-span dimension | Minor |
|---|---:|---:|---:|---:|---:|
| \((13,1,1)\) | 16 × 22 | 15 | 7 | 21 | 48132 |
| \((12,2,1)\) | 56 × 46 | 39 | 7 | 28 | 65270 |
| \((11,3,1)\) | 126 × 79 | 74 | 5 | 28 | 45617 |
| \((11,2,2)\) | 59 × 26 | 25 | 1 | 5 | 308 |
| \((10,4,1)\) | 197 × 89 | 88 | 1 | 10 | 5221 |
| \((12,1,1,1)\) | 16 × 14 | 13 | 1 | 5 | 37625 |
| \((16,1,1)\) | 52 × 48 | 42 | 6 | 28 | 40120 |
| \((15,2,1)\) | 185 × 109 | 105 | 4 | 28 | 60923 |
| \((14,3,1)\) | 429 × 196 | 195 | 1 | 12 | 24791 |

**Shell test.** In the projected flag-minor tableau basis, for each source weight \(w\) and column \(j\), extract \([t^d]\) after substituting \(x_j+t y\) for \(x_j\), multiply by \(1+q(w_j-d)\), and sum over \(j\). Stacking all positive orders \(d\) divisible by 3 gives \(A+qB\) from (1.4). In every surviving block, restricting \(A\) to any one shell \(\sum_j w_j^2=s\) gave full column rank modulo 65537. Thus \(\delta\) is exactly the entire nullity shown above. Moreover, \(\ker A\cap\ker B=0\) over \(\mathbb Q\): no nonzero classical vector works unchanged.

**Exact lift certificate.** The ranks at \(q=1,2\) matched the classical ranks modulo 65537, but equality was certified independently of those samples. Using pivot rows \(I\) and columns \(J\), the free-coordinate solutions of \(Az=0\) were verified on every row over \(\mathbb Q\). Define \(T\) by \((Tv)_J=-A_{I,J}^{-1}(Bv)_I\), with all other coordinates zero. On the smallest \(T\)-invariant span containing \(\ker A\), the computation verified \(ATv=-Bv\) on **every row** for a basis of the reported dimension. Hence \((I-qT)^{-1}z\) is a rational harmonic lift of each \(z\in\ker A\), regular at zero and specializing to \(z\). These lifts remain independent, while the classical pivot minor precludes any larger formal kernel. This rules out the proposed obstruction in the specified sectors and degrees, not in the conjecture as a whole.
