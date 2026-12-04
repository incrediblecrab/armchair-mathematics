REPORT:

**No counterexample was found.** The 16-vertex cube search is exhausted for mixed \(q=2,4,8\) and for \(C_9^4\) with every multiplicity below \(9\). Every admissible profile at those parameters contains a zero sum of the target length.

For \(G=C_{2q}^2\oplus C_q^2\), \(D(G)=6q-3\), so the conjectured threshold is \(k=3\). At length \(L=12q-4\), a \(2q\)-term zero sum already guarantees a \(6q\)-term zero sum by two applications of Lemma 2.1. The remaining profiles were covered exactly by selecting \(2q\) terms from each of three distinct rows, where a row fixes the two \(C_{2q}\) coordinates.

| \(q\) | \(L\) | Target length | Profiles remaining after the \(2q\)-zero filter | Profiles missing the target |
|---:|---:|---:|---:|---:|
| 2 | 20 | 12 | 20,736 | 0 |
| 4 | 44 | 24 | 9,271,334,912 | 0 |
| 8 | 92 | 48 | 468,000,990,216,192 | 0 |

For \(q=2\), the exact indexed count \(N_{12}\) on the 20,736 remaining profiles ranged from **552 to 640**.

For \(C_9^4\), \(D(G)=33\), so the test was for a 36-term zero sum in 68 terms. Complementary-pair selections covered all but **1,536 distinct profiles**, forming five cube-symmetry orbits. Exact length-by-group counting on those five representatives gave \(N_{36}\) between **29,404,867,676,016** and **46,469,339,570,415**. None had zero count.

One exclusion extends to **every ternary power \(q\ge9\)**: all 4,247,100 profiles per parameter with eight vertices of multiplicity \(q-1\) and four further terms outside them contain a \(4q\)-term zero sum. In every case, starting from \(q\) copies of each of four heavy vertices, the search could replace one copy of each with four available terms having the same **integer** coordinate sums. That certificate is independent of \(q\).

The evidence agrees with the conjecture. It rules out these cube searches at the stated parameters, not unrestricted sequences or all profiles at larger powers.
