REPORT:

**No counterexample.** Across all 27 specified \((n,\Delta)\) pairs, every one of the 693 breadth-first competitors had strictly larger distance spectral radius than the complete tree. The extra-internal-vertex hypothesis is ruled out for this family.

| \(\Delta\) | Extra internal vertices | Degree lists | Excluded by mean | Excluded by spectral bounds |
|---:|---:|---:|---:|---:|
| 4 | 1 | 19 | 4 | 15 |
| 4 | 2 | 30 | 23 | 7 |
| 5 | 1 | 56 | 16 | 40 |
| 5 | 2 | 109 | 64 | 45 |
| 6 | 1 | 135 | 54 | 81 |
| 6 | 2 | 344 | 233 | 111 |

Among competitors that passed the mean screen, the smallest gap occurred at \(n=44,\ \Delta=6\). The competitor’s breadth-first internal degree list is eight 6s followed by two 2s; the complete tree’s is eight 6s followed by one 3. Append 34 and 35 ones, respectively. Using the positive integer vector \(x=D^{40}\mathbf1\) for each tree and bounding its radius by the minimum and maximum of \((Dx)_i/x_i\) gives the exact separation
\[
157.32171129\le \rho(C)\le157.32171130
<157.44714928\le\rho(T)\le157.44714929.
\]
At each tested \(\Delta\), the closest mean-screen survivor had **one** extra internal vertex rather than two.

For the 394 lists excluded by the mean, the breadth-first tree already had \(2W/n>\rho(C)\). Since it minimizes \(W\) for its degree sequence, **no placement** of those lists can win. For the other 299 lists, the spectral certificates exclude only the breadth-first placement. The general conjecture remains undecided by this test.
